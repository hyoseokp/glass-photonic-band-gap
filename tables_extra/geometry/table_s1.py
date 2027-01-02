"""Table S1: the crystals with a threefold axis. Run from the root of the package:

python tables_extra/geometry/table_s1.py                     all rows, grid of 192^3 points per cubic cell
python tables_extra/geometry/table_s1.py --quick             without the lengths and the thin shares (seconds)
python tables_extra/geometry/table_s1.py --grid 256 --only silica_1.444

Everything follows from crystals/ and, for the period in wavelengths, from the band edges in data/edges/.
Distances are measured to the zero surface of the level function, interpolated between the grid points.
"""
import argparse
import contextlib
import io
import sys
import time
from pathlib import Path

import numpy as np
import scipy.fft as sf
from scipy.ndimage import distance_transform_edt, label, map_coordinates
from scipy.spatial import cKDTree

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import tables
from crystal import CENTRING, load

T = 2                         # threads
ALL = np.ones((3, 3, 3))      # 26 neighbours
COLUMNS = [("index_1.52", None), ("silica_1.444", None), ("silica_1.444", "channels_silica_1.444"), ("index_1.4142", None), ("index_1.40", None)]
PRINTED = {
    "index_1.52": "136 2160 2.0 -0.4121 0.383 1.502 0.424 2.623 0 -- -- 0.074 0.113 1 <0.1",
    "silica_1.444": "208 3349 2.0 -0.3523 0.397 1.431 0.371 3.090 1 0.107 0.020 0.067 0.096 3 0.2",
    "silica_1.444_channels": "208 3349 2.0 -0.3523 0.396 1.430 0.371 3.092 0 -- -- 0.067 0.096 3 0.2",
    "index_1.4142": "208 479 1.06 -0.3113 0.399 1.399 0.350 3.124 1 0.085 0.041 0.065 0.102 2 0.2",
    "index_1.40": "208 1731 1.6 -0.3295 0.404 1.388 0.339 3.135 1 0.068 0.060 0.067 0.096 3 0.2",
}
ROWS = ["bands below the gap", "coefficients listed", "Gmax/2kn", "y0", "volume fraction", "mean permittivity", "contrast c", "period a/lambda",
        "closed bubbles per primitive cell", "volume of the bubbles, %", "thinnest wall / a", "passage solid / a", "passage air / a",
        "thinner than 0.05a, %", "thinner than 0.03a, %"]


def coefficients(d):
    return np.array(d["hkl"]), np.array(d["re"]) + 1j * np.array(d["im"])


def level(d, n):
    h, c = coefficients(d)
    z = np.zeros((n,) * 3, complex)
    np.add.at(z, tuple((h % n).T), c)
    np.add.at(z, tuple((-h % n).T), c.conj())
    z[0, 0, 0] += d["y0"]
    return sf.ifftn(z, norm="forward", workers=T).real


def open_channels(d, L, holes):
    """min of the scaled level function and the distance from the channels; zero on the surface of the crystal with channels"""
    n = len(L)
    h, c = coefficients(d)
    slope = 2 * np.pi * np.sqrt(2 * (abs(c) ** 2 * (h**2).sum(1)).sum())
    x = np.arange(n) / n
    r = np.stack(np.meshgrid(x, x, x, indexing="ij"), -1).astype(np.float32)
    cap = np.full(L.shape, 9.0, np.float32)
    for t in np.array(CENTRING[d["lattice"]]):
        for hole in holes["holes"]:
            for v in np.array(hole["vectors"]):
                q = r - (np.array(hole["centre"]) + t + v / 2).astype(np.float32)
                q -= np.rint(q)
                q += (v / 2).astype(np.float32)
                s = np.clip(q @ v / (v @ v), 0, 1).astype(np.float32)
                cap = np.minimum(cap, np.sqrt(((q - s[..., None] * v.astype(np.float32)) ** 2).sum(-1)) - holes["radius"])
    return np.minimum(L / slope, cap)


def surface(L, origin, step):
    """points where L = 0 on the edges of the grid"""
    p = []
    for a in range(3):
        u, v = np.moveaxis(L, a, 0)[:-1], np.moveaxis(L, a, 0)[1:]
        i = np.argwhere((u > 0) != (v > 0))
        x, y = u[tuple(i.T)], v[tuple(i.T)]
        i = i.astype(float)
        i[:, 0] += x / (x - y)
        p.append(origin + np.insert(i[:, 1:], a, i[:, 0], axis=1) * step)
    return np.concatenate(p)


def pieces(B):
    """periodic pieces of B: label field and list of (share, rank of the winding vectors); rank 3 runs through in all directions"""
    n = len(B)
    q, k = label(B, ALL)
    if k == 0:
        return q, {}
    links = {}
    for a in range(3):
        u, v = q.take(n - 1, a), q.take(0, a)
        s = np.eye(3, dtype=int)[a]
        for i in (-1, 0, 1):
            for j in (-1, 0, 1):
                w = np.roll(v, (i, j), (0, 1)).copy()      # rows that wrap around are left out
                if i:
                    w[0 if i == 1 else -1] = 0
                if j:
                    w[:, 0 if j == 1 else -1] = 0
                m = (u > 0) & (w > 0)
                for x, y in np.unique(np.stack([u[m], w[m]], 1), axis=0):
                    links.setdefault(x, []).append((y, s))
                    links.setdefault(y, []).append((x, -s))
    size = np.bincount(q.ravel(), minlength=k + 1)
    root, place, out = np.arange(k + 1), {}, {}
    for i in range(1, k + 1):
        if i in place:
            continue
        place[i], stack, cycles, total = np.zeros(3, int), [i], set(), 0
        while stack:
            x = stack.pop()
            root[x] = i
            total += size[x]
            for y, s in links.get(x, []):
                p = place[x] + s
                if y not in place:
                    place[y] = p
                    stack.append(y)
                elif (p != place[y]).any():
                    cycles.add(tuple(p - place[y]))
        out[i] = total / n**3, int(np.linalg.matrix_rank(np.array(list(cycles)))) if cycles else 0
    return root[q], out


def edt(B, n, width=0.08):
    p = int(width * n)
    return distance_transform_edt(np.pad(B, p, mode="wrap")).astype(np.float32)[p:-p, p:-p, p:-p] / n


def runs_through(B):
    return any(r == 3 for _, r in pieces(B)[1].values())


def nearest(L, tree, x):
    """distance of the points x (units of a) from the surface; negative where L < 0"""
    r = map_coordinates(L, (x % 1).T * len(L), order=1, mode="grid-wrap")
    return np.where(r > 0, 1, -1) * tree.query(x % 1, workers=T)[0]


def neck(L, tree, D, raw, v, t, step=0.0005):
    """diameter of the narrow place at the grid point v, at which two parts of D > t meet, on a fine local grid;
    raw = distances on the grid, D = the same with the values of the narrow places that were treated"""
    n = len(L)
    H = int(0.055 * n)
    i = [np.arange(x - H, x + H + 1) % n for x in v]
    q, _ = label(D[np.ix_(*i)] > t + 1e-6, ALL)
    near = [k for k in np.unique(q[H - 1:H + 2, H - 1:H + 2, H - 1:H + 2]) if k]
    ends = []
    for k in sorted(near, key=lambda k: -(q == k).sum())[:2]:
        x = np.argwhere(q == k) - H
        x = x[np.linalg.norm(x, axis=1) < 0.035 * n]
        ends.append(x[raw[tuple(((x + v) % n).T)].argmax()] / n)
    if len(ends) < 2:
        return None                                   # another point with nearly the same distance
    m0 = round(0.045 / step)
    g = np.arange(-m0, m0 + 1) * step
    x = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1)
    c = map_coordinates(np.minimum(raw, t + 0.03), ((x + v / n) % 1 * n).reshape(-1, 3).T, order=1, mode="grid-wrap").reshape(x.shape[:3])
    F = np.where(c > t + 0.01, 9.0, 0.0)              # clearly wider than the neck
    w = (c <= t + 0.01) & (c > t - 0.02)
    F[w] = 2 * nearest(L, tree, x[w] + v / n)
    e = []
    for y in ends:                                    # widest place of the fine grid next to the end
        k = np.maximum(np.rint((y - 1 / n) / step).astype(int) + m0, 0)
        z = F[tuple(slice(a, a + round(2 / n / step) + 1) for a in k)]
        e.append(tuple(k + np.unravel_index(z.argmax(), z.shape)))
    lo, hi = t, t + 0.01
    while hi - lo > 1e-5:
        m = (lo + hi) / 2
        q, _ = label(F >= m, ALL)
        lo, hi = (m, hi) if q[e[0]] and q[e[0]] == q[e[1]] else (lo, m)
    return lo


def passage(L, e, tree, centred=True):
    """diameter of the largest sphere that moves through L > 0 in all three directions, and the value on the grid alone. The
    narrow place that limits the sphere on the grid is calculated on a fine local grid and set to that value, then the next one is
    looked for. If a place treated before limits the sphere, its value is a result; this place is closed and other ways are tried
    as long as the value on the grid is less than one grid step below the best result"""
    n = len(L)

    def bisect(lo, hi, tol):
        while hi - lo > tol:
            m = (lo + hi) / 2
            lo, hi = (m, hi) if runs_through(D >= m) else (lo, m)
        return lo, hi

    D = 2 * e
    first = bisect(0.02, 0.16, 2e-3)[0]
    lo, hi = first - 1.6 / n - 2e-3, first + 6e-3
    D = np.where(D >= hi + 2 / n, 9, 0).astype(np.float32)
    w = (2 * e > lo) & (2 * e < hi + 2 / n) & (L > 0)
    D[w] = 2 * tree.query(np.argwhere(w) / n, workers=T)[0]
    raw, done, grid, best, count = D.copy(), {}, None, 0.0, 0
    ball = np.argwhere(np.ones((9, 9, 9))) - 4
    start = lo
    for _ in range(40):
        lo = max(start, best - 1 / n)
        if not runs_through(D >= lo):
            break
        lo, top = bisect(lo, hi, 1e-6)
        grid = grid or lo
        points = [tuple(v) for v in np.argwhere((D >= lo - 1e-6) & (D <= top + 1e-6))]
        old = [v for v in points if v in done]
        if old:
            v, u = old[0], done[old[0]]
            best = max(best, u)
        else:
            for v in points:
                u = neck(L, tree, D, raw, np.array(v), top)
                if u is not None:
                    break
            else:
                best = max(best, lo)
                break
            count += 1
        for x in [np.roll(v, k) + s for k in range(3) for s in ((0, n // 2) if centred else (0,))]:         # threefold axis and centering
            if u <= best:                                                            # closed
                z = tuple(((x + ball) % n).T)
                D[z] = np.where(raw[z] <= u, 0, D[z])
            else:
                for y in np.ndindex(3, 3, 3):
                    z = tuple((x + np.array(y) - 1) % n)
                    if D[z] < u:
                        D[z], done[z] = u, u
    return best, grid, count


def thinner(L, e, tree, t, sample=4000):
    """share of L > 0 that no sphere of diameter t in L > 0 reaches. Points reached by spheres centered on the grid are reached; for
    a random sample of the others the center is searched continuously"""
    n = len(L)
    B = L > 0
    w = B & (abs(e - t / 2) < 1.6 / n)
    core = e > t / 2
    core[w] = tree.query(np.argwhere(w) / n, workers=T)[0] >= t / 2
    x = np.argwhere(B & (edt(~core, n) > t / 2))
    share = len(x) / B.sum()
    rng = np.random.default_rng(0)
    x = x[rng.permutation(len(x))[:sample]] / n
    g = np.linspace(-1, 1, 9)
    g = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3) * t / 2
    g = g[np.linalg.norm(g, axis=1) <= t / 2 + 1e-9]
    d = nearest(L, tree, (x[:, None] + g).reshape(-1, 3)).reshape(len(x), -1)
    best = d.max(1)
    c = g[np.argsort(-d, axis=1)[:, :3]]                            # three best centers relative to the point
    f = np.array(list(np.ndindex(3, 3, 3))) - 1.0
    step = t / 16
    for _ in range(8):
        o = np.where(best < t / 2)[0]
        y = c[o][:, :, None] + step * f
        y *= np.minimum(1, t / 2 / np.maximum(np.linalg.norm(y, axis=-1, keepdims=True), 1e-12))
        d = nearest(L, tree, (x[o][:, None, None] + y).reshape(-1, 3)).reshape(len(o), 3, -1)
        c[o] = np.take_along_axis(y, d.argmax(2)[..., None, None], 2)[:, :, 0]
        best[o] = np.maximum(best[o], d.max((1, 2)))
        step /= 1.6
    return share * (best < 0.999 * t / 2).mean(), share


def local(d, centre, half=0.12, step=0.001):
    """level function on a fine grid around a point"""
    h, c = coefficients(d)
    R = abs(h).max()
    C = np.zeros((2 * R + 1,) * 3, complex)
    np.add.at(C, tuple((h + R).T), c)
    np.add.at(C, tuple((R - h).T), c.conj())
    g = np.arange(-round(half / step), round(half / step) + 1) * step
    for x in centre:
        C = np.tensordot(C, np.exp(2j * np.pi * np.outer(np.arange(-R, R + 1), x + g)), (0, 0))
    return C.real + d["y0"], g


def bubble(d, centre):
    """volume of one bubble and smallest distance between its surface and that of the open air"""
    L, g = local(d, centre)
    step = g[1] - g[0]
    q, _ = label(L <= 0)
    m = len(g) // 2
    inside = q == q[m, m, m]
    assert q[m, m, m] and not (inside[[0, -1]].any() or inside[:, [0, -1]].any() or inside[:, :, [0, -1]].any())
    one = surface(np.where(inside | (L > 0), L, 1e-9), g[0], step)
    rest = surface(np.where(inside, 1e-9, L), g[0], step)
    return inside.sum() * step**3, cKDTree(rest).query(one, workers=T)[0].min()


def edges():
    s = io.StringIO()
    with contextlib.redirect_stdout(s):
        tables.gaps()
    return {x.split()[0]: [float(v) for v in x.split("edges ")[1].split(";")[0].split()] for x in s.getvalue().splitlines()}


def column(name, channel_file, n, quick, limits):
    d = load(ROOT / "crystals" / f"{name}.json")
    N, eps = d["bands_below_gap"], d["index"] ** 2 if name != "index_1.4142" else 2.0
    h, _ = coefficients(d)
    kna = (6 * np.pi**2 * N) ** (1 / 3)
    L = level(d, n)
    if channel_file:
        L = open_channels(d, L, load(ROOT / "crystals" / f"{channel_file}.json"))
    S = L > 0
    f = S.mean()
    mean = 1 + (eps - 1) * f
    out = [f"{N}", f"{len(h)}", f"{2 * np.pi * np.linalg.norm(h, axis=1).max() / 2 / kna:.3f}", f"{d['y0']:.4f}", f"{f:.4f}", f"{mean:.4f}",
           f"{(eps - 1) * np.sqrt(f * (1 - f)) / mean:.4f}", f"{kna / 2 / np.pi * np.sqrt(np.mean(limits)):.4f}"]
    q, p = pieces(~S)
    closed = [i for i, (_, r) in p.items() if r == 0]
    out.append(f"{len(closed) / len(CENTRING[d['lattice']]):g}")
    networks = [sum(r == 3 for _, r in x.values()) for x in (pieces(S)[1], p)]
    solids = len(pieces(S)[1])
    if closed:
        x = np.argwhere(q == closed[0]) / n
        centre = np.angle(np.exp(2j * np.pi * x).mean(0)) / (2 * np.pi) % 1
        v, wall = bubble(d, centre)
        out += [f"{100 * v * len(closed):.4f}", f"{wall:.4f}"]
        note = f"bubble at {np.round(centre, 4).tolist()} a"
    else:
        out += ["--", "--"]
        note = "no closed bubble"
    del q
    note += f"; pieces of the solid {solids}; connected networks of solid and air {networks}"
    if quick:
        return out, note
    pad = int(0.09 * n) + 1
    tree = cKDTree(surface(np.pad(L, pad, mode="wrap"), -pad / n, 1 / n), balanced_tree=False, compact_nodes=False)
    e = edt(S, n)
    solid = passage(L, e, tree)
    thin = [thinner(L, e, tree, t) for t in (0.05, 0.03)]
    air = passage(-L, edt(~S, n), tree)
    out += [f"{solid[0]:.4f}", f"{air[0]:.4f}"] + [f"{100 * t[0]:.2f}" for t in thin]
    note += (f"\n  passages on the grid alone {solid[1]:.4f} and {air[1]:.4f} a, narrow places treated {solid[2]} and {air[2]}; "
             f"thin shares with centers on the grid alone {100 * thin[0][1]:.2f} and {100 * thin[1][1]:.2f} %")
    return out, note


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--grid", type=int, default=192)
    p.add_argument("--only", help="name of a column, e.g. silica_1.444_channels")
    p.add_argument("--quick", action="store_true")
    a = p.parse_args()
    limits = edges()
    for name, ch in COLUMNS:
        key = name + ("_channels" if ch else "")
        if a.only and a.only != key:
            continue
        t = time.time()
        out, note = column(name, ch, a.grid, a.quick, limits[key])
        print(f"\n{key}, grid {a.grid}, {time.time() - t:.0f} s\n  {note}")
        for row, v, w in zip(ROWS, out, PRINTED[key].split()):
            print(f"  {row:35s} {v:>9s}   table {w}", flush=True)
