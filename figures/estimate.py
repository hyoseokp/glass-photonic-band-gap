"""Estimate of the gap width, width = c sqrt(D/pi) - D, and its comparison with the calculated gaps. No number is fitted.

python figures/estimate.py              overlaps D, closing indices, widths, share of c^2 (about a minute on a CPU)

N bands lie below the gap. D is the overlap of bands N and N+1 of a uniform medium folded into the Brillouin zone,
relative to their middle. c is the rms contrast of the permittivity, at most (n - 1/n)/2 for a material of index n in air.
Of c^2 a share of about 2/pi belongs to gratings that can reflect light at the gap, and a fraction D/2 of these acts on one direction.
"""
import json
import os
import sys
from math import pi, sqrt

import numpy as np
from scipy.spatial import cKDTree

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + "/"
sys.path.insert(0, ROOT)
from crystal import CENTRING, level, load  # noqa: E402

CELLS = {"sc": 1, "bcc": 2, "fcc": 4}  # primitive cells per cubic cell


def overlap(lattice, N, n=33, seeds=100, steps=12):
    """D from the (N/2)-th and (N/2+1)-th shortest |k + G|, two polarizations each (units 2 pi / a)"""
    r = np.arange(-9, 10)
    G = np.stack(np.meshgrid(r, r, r, indexing="ij"), -1).reshape(-1, 3)
    G = G[(np.array(CENTRING[lattice]) @ G.T % 1 == 0).all(0)]  # reciprocal vectors of the cubic cell allowed by the centring
    tree = cKDTree(G)
    m = N // 2
    e = []
    for j, s in ((m, 1), (m + 1, -1)):  # maximum of band N, minimum of band N + 1
        f = lambda k: s * tree.query(k, k=[j])[0][:, 0]  # noqa: E731
        x = np.linspace(0, 1, n)
        k = np.stack(np.meshgrid(x, x, x, indexing="ij"), -1).reshape(-1, 3)
        k = k[(k[:, 0] >= k[:, 1]) & (k[:, 1] >= k[:, 2])]  # contains the irreducible part of the zone
        k = k[np.argsort(-f(k))[:seeds]]
        h = 1 / (n - 1)
        d = np.stack(np.meshgrid(*[np.linspace(-1, 1, 9)] * 3, indexing="ij"), -1).reshape(-1, 3)
        for _ in range(steps):
            q = k[:, None] + h * d
            k = q[np.arange(len(k)), f(q.reshape(-1, 3)).reshape(len(k), -1).argmax(1)]
            h *= 0.3
        e.append(s * f(k).max())
    return 2 * (e[0] - e[1]) / (e[0] + e[1])


def contrast(n):
    return (n - 1 / n) / 2


def width(n, D):
    """percent of the frequency"""
    return 100 * (contrast(n) * sqrt(D / pi) - D)


def share(file, D, M=160):
    """share of c^2 in the components with |G| <= (1 + D) 2 k0"""
    d = load(file)
    e = np.where(level(d, M) > 0, d["index"] ** 2, 1.0)
    F = abs(np.fft.fftn(e / e.mean() - 1) / e.size) ** 2
    g = np.fft.fftfreq(M, 1 / M)
    q = np.sqrt(g[:, None, None] ** 2 + g[None, :, None] ** 2 + g[None, None, :] ** 2)
    k0 = (3 * d["bands_below_gap"] * CELLS[d["lattice"]] / (8 * pi)) ** (1 / 3)  # radius of the sphere that holds the bands below the gap
    return F[q <= (1 + D) * 2 * k0].sum() / F.sum(), sqrt(F.sum())


if __name__ == "__main__":
    cells = json.load(open(ROOT + "data/figures/figure2.json"))["closing_index"]
    D = {(o["lattice"], o["bands"]): overlap(o["lattice"], o["bands"]) for o in cells}
    print("cell      D (%)  closing index: calculated  estimated  ratio of the contrasts  share of c^2")
    r, S = [], []
    for o in cells:
        l, N, n = o["lattice"], o["bands"], o["index"]
        d = D[l, N]
        f = "index_1.40" if (l, N) == ("bcc", 208) else f"other_band_numbers/{l}_{N}"
        S.append(share(ROOT + f"crystals/{f}.json", d)[0])
        r.append(contrast(n) / sqrt(pi * d))
        print(f"{l} {N:4d} {100 * d:7.2f} {n:26.2f} {sqrt(1 + pi * d) + sqrt(pi * d):10.2f} {r[-1]:23.3f} {S[-1]:13.3f}")
    r = np.array(r)
    print(f"mean difference of the contrasts {100 * abs(r - 1).mean():.1f} %, largest {100 * abs(r - 1).max():.1f} %; shares {min(S):.2f} to {max(S):.2f}, 2/pi = {2 / pi:.2f}")
    a, c = share(ROOT + "crystals/silica_1.444_G1.json", D["bcc", 208])
    print(f"silica crystal: c = {c:.2f}, share {a:.2f}")
    W = {136: [(1.45, .168), (1.48, .442), (1.52, .836), (1.6, 1.499), (1.7, 2.212), (2., 4.797), (2.2, 6.6), (2.5, 8.8)],
         208: [(1.3835, .007), (1.4, .049), (1.4142, .091), (1.444, .375)]}
    for N, L in W.items():
        print(f"{N} bands, index: estimated width (calculated), %:", *(f"{n:g}: {width(n, D['bcc', N]):.2f} ({w:g})" for n, w in L))
    d = D["bcc", 208]
    print(f"silica, 208 bands: {100 * contrast(1.444) * sqrt(d / pi):.3f} - {100 * d:.3f} = {width(1.444, d):.3f} %")
    d = D["fcc", 12]
    print(f"silica, 12 bands (fcc): {100 * contrast(1.444) * sqrt(d / pi):.1f} - {100 * d:.1f} %, no gap")
