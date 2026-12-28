"""Table S2: best crystals of the lattices and band numbers of Fig. 2(b). Run from the root of the package:

python tables_extra/geometry/table_s2.py             all columns
python tables_extra/geometry/table_s2.py --slopes    the slope of the gap against the index is calculated again with plane waves
                                                     (bands/ff.py, PyTorch on the CPU, minutes); --only fcc_12 for one crystal

Contrast, share, pairs, N_eff and largest component: Fourier transform of the sharp structure of crystals/.
n_c: levels on the grids, extrapolated, in records/closing_levels.jsonl; for bcc and N = 208 in data/edges/index_1.40.jsonl.
"""
import argparse
import contextlib
import io
import json
import os
import sys
import time
from pathlib import Path

import numpy as np
import scipy.fft as sf

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
import tables
from crystal import load

PRINTED = """fcc 12 1.80 1.796 0.592 0.47 16 10 0.109
fcc 30 1.71 1.706 0.544 0.63 52 20 0.083
fcc 44 1.77 1.793 0.605 0.39 34 17 0.088
fcc 118 1.50 1.516 0.419 0.41 115 56 0.040
fcc 168 1.53 1.540 0.438 0.37 205 80 0.036
fcc 196 1.49 1.520 0.427 0.34 205 91 0.031
sc 28 1.94 1.946 0.662 0.29 33 9 0.105
sc 40 1.70 1.713 0.541 0.54 43 20 0.075
sc 96 1.57 1.591 0.473 0.33 105 49 0.043
bcc 12 1.93 1.928 0.673 0.08 6 6 0.063
bcc 26 1.88 1.883 0.630 0.32 40 17 0.077
bcc 136 1.42 1.421 0.356 0.48 153 68 0.030
bcc 208 1.39 1.400 0.339 0.43 214 65 0.027"""
CELLS = {"sc": 1, "bcc": 2, "fcc": 4}      # primitive cells in the cubic cell
ALLOWED = {"sc": lambda h: h[0] == h[0], "bcc": lambda h: h.sum(0) % 2 == 0, "fcc": lambda h: (h[0] % 2 == h[1] % 2) & (h[1] % 2 == h[2] % 2)}


def shell(d, period, n=192):
    """contrast c, share of c^2, number of pairs, N_eff and largest |eps_G|/mean in the shell 0.85 < |G|/2k0 < 1.05;
    period = a/lambda at the center of the gap"""
    h, c = np.array(d["hkl"]), np.array(d["re"]) + 1j * np.array(d["im"])
    z = np.zeros((n,) * 3, complex)
    np.add.at(z, tuple((h % n).T), c)
    np.add.at(z, tuple((-h % n).T), c.conj())
    z[0, 0, 0] += d["y0"]
    s = sf.ifftn(z, norm="forward", workers=2).real > 0
    f, eps = s.mean(), d["index"] ** 2
    mean = 1 + (eps - 1) * f
    p = abs(sf.fftn(s.astype(float), norm="forward", workers=2) * (eps - 1) / mean) ** 2
    m = np.rint(np.fft.fftfreq(n, 1 / n)).astype(int)
    g = np.stack(np.meshgrid(m, m, m, indexing="ij"))
    x = np.sqrt((g**2).sum(0)) / (2 * mean**0.5 * period)      # |G|/2k0
    p = p[(x > 0.85) & (x < 1.05) & ALLOWED[d["lattice"]](g)]
    c2 = (eps - 1) ** 2 * f * (1 - f) / mean**2
    return c2**0.5, p.sum() / c2, len(p) // 2, p.sum() ** 2 / (p**2).sum() / 2, p.max() ** 0.5


def gap(lower, upper):
    return 200 * (np.min(upper) - np.max(lower)) / (np.min(upper) + np.max(lower))


def limit(r):
    """gap in per cent of the energy after extrapolation of every level with an error ~ 1/M^2, gaps on the grids, center of the gap"""
    a, b = r["levels"][-2:]
    w = b["M"] ** 2 / (b["M"] ** 2 - a["M"] ** 2)
    e = [w * np.array(b[s]) - (w - 1) * np.array(a[s]) for s in ("lower", "upper")]
    return gap(*e), {q["M"]: gap(q["lower"], q["upper"]) for q in r["levels"]}, (e[0].max() + e[1].min()) / 2


def closing(r, slope):
    """index at which the gap closes, from the limit and the slope; and, where the zone was searched again at a lower index, from
    the levels at the limiting Bloch vectors of both indices"""
    g, grids, _ = limit(r)
    i = r["permittivity"] ** 0.5
    if "shifted" not in r:
        return i - g / slope, g
    M = min(q["M"] for q in r["shifted"])
    low, high = [{tuple(np.round(q["k"], 4)): q for q in r["shifted"] if q["index"] == v and q["M"] == M} for v in sorted({q["index"] for q in r["shifted"]})]
    keys = [k for k in low if k in high]
    i0, i1 = (next(iter(q.values()))["index"] for q in (low, high))
    t = np.linspace(0, 1, 2001)
    e = {s: np.array([low[k][s] + (high[k][s] - low[k][s]) * t for k in keys]) for s in ("lower", "upper")}
    lo, hi = e["lower"].max(0), e["upper"].min(0)
    return np.interp(0, 200 * (hi - lo) / (hi + lo) + g - grids[M], i0 + (i1 - i0) * t), g


def slope(name, k):
    """slope of the gap (per cent of the energy) against the index at fixed shape at the Bloch vectors k, permittivity 1 % lower and higher"""
    os.environ.setdefault("DEV", "cpu")
    sys.path.insert(0, str(ROOT / "bands"))
    import torch
    from ff import FF
    torch.set_grad_enabled(False)
    torch.set_num_threads(2)
    d = json.loads(open(ROOT / "crystals" / "search_format" / f"{name}.jsonl", encoding="utf-8").readline())
    n = d["n"]
    more = dict(gm=d.get("gm") or 1.06) if n > 60 else dict(gm=1.25 if n > 20 else 1.6, pw=(0.5, 1.7))
    c = FF(d["lat"], n, d.get("sg") or "P1", cq=2.0 if n > 60 else 3.0, dev="cpu", single=True, **more)
    v = []
    for R in (0.99 * d["R"], 1.01 * d["R"]):
        eh = c.eh(np.array(d["y"]), R)
        w = np.concatenate([np.asarray(c.bands(eh, q[None], d["E"], 1)) for q in np.array(k)])
        v.append((gap(w[:, 0], w[:, 1]), R**0.5))
    return (v[1][0] - v[0][0]) / (v[1][1] - v[0][1])


def last_crystal():
    """bcc, N = 208: gap in the limit as in python tables.py gaps; slope 11 % per unit of the index, stored"""
    s = io.StringIO()
    with contextlib.redirect_stdout(s):
        tables.gaps()
    g = next(float(x.split("limit ")[1].split(";")[0]) for x in s.getvalue().splitlines() if x.split()[0] == "index_1.40")
    k = {tuple(np.round(q["k"], 4)) for q in tables.read(str(ROOT / "data" / "edges" / "index_1.40.jsonl"))}
    return g, 11.0, sorted(k)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--slopes", action="store_true")
    p.add_argument("--only", help="for example fcc_12")
    a = p.parse_args()
    records = {(r["lattice"], r["bands"]): r for r in map(json.loads, open(HERE / "records" / "closing_levels.jsonl", encoding="utf-8"))}
    print("lattice N | n_c, index, c, share, pairs, N_eff, largest | the same in the table | gap in the limit at the index, % of the frequency")
    for line in PRINTED.splitlines():
        lat, n, *printed = line.split()
        n = int(n)
        if a.only and a.only != f"{lat}_{n}":
            continue
        d = load(ROOT / "crystals" / ("index_1.40.json" if n == 208 else f"other_band_numbers/{lat}_{n}.json"))
        t = time.time()
        if n == 208:
            g, s, k = last_crystal()
        else:
            r = records[lat, n]
            s, k = r["slope"], r["k"]
        text = f"stored slope {s:.1f}"
        if a.slopes:
            stored, s = s, slope("index_1.40" if n == 208 else f"{lat}_{n}", k)
            text += f", calculated {s:.2f} ({len(k)} Bloch vectors, {time.time() - t:.0f} s)"
        if n == 208:
            nc = d["index"] - g / s
        else:
            nc, g = closing(r, s)
            if "shifted" in r:
                text += ", n_c from the levels at the lower index"
        period = d["period_over_wavelength"] if n == 208 else (limit(r)[2] * (3 * np.pi**2 * n * CELLS[lat]) ** (2 / 3)) ** 0.5 / (2 * np.pi)
        c, share, pairs, neff, top = shell(d, period)
        print(f"{lat:3s} {n:3d} | {nc:.4f} {d['index']:.4f} {c:.4f} {share:.4f} {pairs:3d} {neff:5.2f} {top:.4f} | {' '.join(printed)} | {g / 2:+.3f}; {text}; a/lambda {period:.4f}, in the file of the crystal {d['period_over_wavelength']:.4f}", flush=True)
