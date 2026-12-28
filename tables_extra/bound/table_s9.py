"""Table S9 of the Supplemental Material: contrast, bounds and scattering of three crystals.

python table_s9.py              grids of 192 (counting) and 160 (mean free path) points, trial fields 64 points and 24 directions
python table_s9.py --only 1.444 one crystal (1.52, 1.444 or 1.40)
"""
import argparse
import json
import os
import time

import numpy as np
import scipy.fft as sf

from integrals import inn, out

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
WORKERS = 2                                                      # threads of the Fourier transformations
P = .5 * np.array([[-1, 1, 1], [1, -1, 1], [1, 1, -1.]])         # rows: primitive vectors of the bcc lattice in units of a
Bv = np.linalg.inv(P).T                                          # reciprocal vectors without 2 pi, rows

# name in crystals/, lower and upper edge of the gap in energy, extrapolated to an infinitely fine grid (python tables.py gaps)
CRYSTALS = {"1.52": ("index_1.52", .67060, .68190), "1.444": ("silica_1.444", .70478, .70916), "1.40": ("index_1.40", .72695, .72766)}
ROWS = [  # key, label, format, factor, printed values
    ("ce", "c_e", "%.3f", 1, (.424, .371, .339)),
    ("ci", "c_i", "%.3f", 1, (.352, .321, .300)),
    ("rho", "1-rho", "%.3f", 1, (.149, .119, .102)),
    ("q", "q", "%.3f", 1, (.095, .071, .062)),
    ("mean", "<k0/|G|>", "%.2f", 1, (.53, .52, .54)),
    ("ratio", "Bound, index ratio (%)", "%.1f", 100, (41.3, 36.3, 33.3)),
    ("elem", "Bound, Eq. (elem) (%)", "%.1f", 100, (43.9, 38.1, 34.7)),
    ("count", "Bound, Eq. (lcount) (%)", "%.1f", 100, (30.5, 25.6, 23.1)),
    ("resid", "Bound, Eq. (resid) (%)", "%.1f", 100, (14.9, 11.9, 10.6)),
    ("gap", "Calculated gap (%)", "%.2f", 100, (.84, .31, .05)),
    ("ls", "k0 l_s, scalar wave", "%.1f", 1, (17.2, 21.5, 24.0)),
    ("ll", "k0 l_s, light", "%.1f", 1, (22.5, 28.0, 31.2)),
    ("lam", "l_s/lambda, light", "%.2f", 1, (2.93, 3.73, 4.22)),
]


def frequency(g):
    """relative width in frequency from the relative width g in energy"""
    return (np.sqrt(1 + g / 2) - np.sqrt(1 - g / 2)) / ((np.sqrt(1 + g / 2) + np.sqrt(1 - g / 2)) / 2)


def kvec(M):
    """reciprocal vectors of the grid in units of 2 pi / a"""
    r = np.rint(np.fft.fftfreq(M, 1 / M)); G = np.zeros((M, M, M, 3))
    for i, s in enumerate(((M, 1, 1), (1, M, 1), (1, 1, M))):
        G += r.reshape(s)[..., None] * Bv[i]
    return G


def crystal(name, E1, E2, M):
    """solid (True) on M^3 points of the primitive cell, permittivity, mean of eps and of 1/eps, k0 in units of 2 pi / a"""
    with open(os.path.join(ROOT, "crystals", name + ".json"), encoding="utf-8") as f:
        d = json.load(f)
    assert d["lattice"] == "bcc"
    h = np.array(d["hkl"]); c = np.array(d["re"]) + 1j * np.array(d["im"]); n = np.rint(h @ P.T).astype(int)
    assert abs(n).max() < M // 2, "grid too coarse"
    F = np.zeros((M, M, M), complex); np.add.at(F, tuple((n % M).T), c); np.add.at(F, tuple((-n % M).T), c.conj()); F[0, 0, 0] += d["y0"]
    th = sf.ifftn(F, norm="forward", workers=WORKERS).real > 0
    n2 = d["index"]**2; phi = th.mean(); me = 1 + (n2 - 1) * phi; mi = 1 + (1 / n2 - 1) * phi
    return th, n2, me, mi, np.sqrt(me * (E1 + E2) / 2) * (6 * np.pi**2 * d["bands_below_gap"])**(1 / 3) / 2 / np.pi


def counting(name, E1, E2, M, steps=11):
    """contrasts, q, elementary bound and the largest gap that Eq. (lcount) allows"""
    th, n2, me, mi, k0 = crystal(name, E1, E2, M); rho = 1 / me / mi
    Z = np.abs(sf.fftn(th.astype(float), norm="forward", workers=WORKERS))**2; Z[0, 0, 0] = 0
    s = np.rint((kvec(M)**2).sum(-1) * 2).astype(int); w = np.bincount(s.ravel(), Z.ravel()); u = np.nonzero(w > 0)[0]; w = w[u]; G = np.sqrt(u / 2.) / k0
    fz = ((n2 - 1) / me)**2; fe = ((1 / n2 - 1) / mi)**2; big = max(fz, fe)            # both sums have the same w, so that the larger one is the same for all G
    Gx = np.concatenate([G[G < 3.2], np.geomspace(3.2, G.max() * 1.001, 40)])

    def sides(g, x):
        a, b = 1 - g / 2, 1 + g / 2; e = a + x * g / 2; f = rho * b - x * g / 2
        if f <= e:
            return -1., 1.
        Io = np.array([out(v, a, e, True) for v in Gx]); Ii = np.array([inn(v, rho * b, f, True) if v < 2.6 else 0. for v in Gx])
        r = (w * (fz * a * a * np.interp(G, Gx, Io / Gx) + fe * np.interp(G, Gx, Ii / Gx))).sum() / 16 / np.pi**2
        return (f**1.5 - e**1.5) / 3 / np.pi**2, r
    lo, hi = .2, .9
    for _ in range(steps):
        g = (lo + hi) / 2; ok = True
        for x in (.3, .4, .5, .6):                                                     # x = 2d/g
            l, r = sides(g, x)
            if l > r:
                ok = False
                break
        lo, hi = (g, hi) if ok else (lo, g)
    q = big * (w / G).sum(); n = n2**.5
    return dict(ce=(fz * w.sum())**.5, ci=(fe * w.sum())**.5, rho=1 - rho, q=q, mean=q / (big * w.sum()), ratio=2 * (n - 1) / (n + 1),
                elem=frequency(2 * np.sqrt(1 / rho - 1)), count=frequency((lo + hi) / 2), gap=frequency(2 * (E2 - E1) / (E1 + E2)))


def trial(name, E1, E2, M, nd):
    """largest gap that Eq. (resid) allows with the trial fields, tau = 0.7 w, mean over nd directions spread evenly over the sphere and both polarizations"""
    th, n2, me, mi, k0 = crystal(name, E1, E2, M); m = ((1 + (n2 - 1) * th) / me).astype(np.float32); z = m - 1; w = float(abs(z).max())
    Zk = sf.fftn(z.astype(np.complex64), norm="forward", workers=WORKERS); Zk[0, 0, 0] = 0; K = (kvec(M) / k0).astype(np.float32); t = .7 * w
    i = np.arange(nd) + .5; c = 1 - 2 * i / nd; f = np.pi * (1 + 5**.5) * i; ps = np.stack([np.sqrt(1 - c * c) * np.cos(f), np.sqrt(1 - c * c) * np.sin(f), c], 1); A = B = 0.
    for p in ps:
        q = K + p.astype(np.float32); q2 = (q**2).sum(-1); y = q2 - 1; den = y * y + t * t
        u = np.cross(p, [.31, .52, .79]); u /= np.linalg.norm(u); v = np.cross(p, u)
        for s in (u, v):
            s = s.astype(np.float32); a = (q @ s) / np.maximum(q2, 1e-12)
            for j in range(3):
                PL = a * q[..., j]; PT = s[j] - PL; x = sf.ifftn(Zk * ((y / den) * PT - PL), norm="forward", workers=WORKERS)
                r = -sf.ifftn(Zk * (t * t / den) * PT, norm="forward", workers=WORKERS) - z * x
                A += (m * np.abs(s[j] + x)**2).mean(dtype=np.float64); B += (np.abs(r)**2 / m).mean(dtype=np.float64)
    return dict(resid=frequency(2 * np.sqrt(B / A)))


def freepath(name, E1, E2, M):
    """mean free path for single scattering"""
    th, n2, me, mi, k0 = crystal(name, E1, E2, M)
    Z = np.abs(sf.fftn(th.astype(np.float32), norm="forward", workers=WORKERS))**2; Z[0, 0, 0] = 0
    G = np.sqrt((kvec(M)**2).sum(-1)) / k0; w = (G > 0) & (G < 2); g = G[w]; c = 1 - g * g / 2; z = Z[w] * ((n2 - 1) / me)**2
    ls = 4 / np.pi / (z / g).sum(); ll = 4 / np.pi / (z / g * (1 + c * c) / 2).sum()
    return dict(ls=ls, ll=ll, lam=ll / (2 * np.pi * np.sqrt(me)))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", choices=list(CRYSTALS))
    a = ap.parse_args()
    grids = (192, 64, 24, 160)
    print("grids: counting %d, trial fields %d with %d directions, mean free path %d" % grids)
    bad = 0
    for j, (index, (name, E1, E2)) in enumerate(CRYSTALS.items()):
        if a.only and index != a.only:
            continue
        t = time.time(); v = counting(name, E1, E2, grids[0]); t1 = time.time(); v |= trial(name, E1, E2, *grids[1:3]); t2 = time.time(); v |= freepath(name, E1, E2, grids[3])
        print("\nindex %s   (%.0f s + %.0f s + %.0f s)\n%-26s%12s%10s%10s" % (index, t1 - t, t2 - t1, time.time() - t2, "", "calculated", "rounded", "printed"))
        for key, label, form, factor, printed in ROWS:
            x = v[key] * factor; same = form % x == form % printed[j]; bad += not same
            print("%-26s%12.5f%10s%10s%s" % (label, x, form % x, form % printed[j], "" if same else "   differs"), flush=True)
    print("\nentries that differ from the table:", bad)
