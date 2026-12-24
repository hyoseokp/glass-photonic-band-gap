"""The crystals as level functions, L(r) = y0 + sum_h [c_h exp(2 pi i h.r/a) + c.c.], solid where L > 0.

python crystal.py crystals/silica_1.444.json                      prints the main properties
python crystal.py crystals/silica_1.444.json --grid 128 OUT.npz   writes the solid (True) on a grid of 128^3 points of the cubic cell
--channels crystals/channels_silica_1.444.json                    removes the channels that open the closed bubbles
"""
import argparse
import json

import numpy as np

CENTRING = {
    "sc": [[0, 0, 0]],
    "bcc": [[0, 0, 0], [0.5, 0.5, 0.5]],
    "fcc": [[0, 0, 0], [0, 0.5, 0.5], [0.5, 0, 0.5], [0.5, 0.5, 0]],
}


def load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def level(crystal, n):
    """L on n^3 points r = (i, j, k) a / n of the cubic cell."""
    h = np.array(crystal["hkl"])
    c = np.array(crystal["re"]) + 1j * np.array(crystal["im"])
    if n <= 2 * abs(h).max():
        raise ValueError(f"at least {2 * abs(h).max() + 1} points per edge are needed")
    z = np.zeros((n, n, n), complex)
    np.add.at(z, tuple((h % n).T), c)
    np.add.at(z, tuple((-h % n).T), c.conj())
    z[0, 0, 0] += crystal["y0"]
    return np.fft.ifftn(z, norm="forward").real


def channels(crystal, holes, n):
    """True inside the channels: straight cylinders with round ends."""
    x = np.arange(n) / n
    r = np.stack(np.meshgrid(x, x, x, indexing="ij"), -1)
    cut = np.zeros((n, n, n), bool)
    for t in np.array(CENTRING[crystal["lattice"]]):
        for hole in holes["holes"]:
            for v in np.array(hole["vectors"]):
                d = r - (np.array(hole["centre"]) + t) - v / 2
                d -= np.rint(d)
                d += v / 2
                s = np.clip(d @ v / (v @ v), 0, 1)
                cut |= ((d - s[..., None] * v) ** 2).sum(-1) < holes["radius"] ** 2
    return cut


def solid(crystal, n, holes=None):
    s = level(crystal, n) > 0
    return s & ~channels(crystal, holes, n) if holes else s


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("crystal")
    p.add_argument("--grid", nargs=2, metavar=("N", "OUT.npz"))
    p.add_argument("--channels")
    a = p.parse_args()
    d = load(a.crystal)
    holes = load(a.channels) if a.channels else None
    s = solid(d, int(a.grid[0]) if a.grid else 128, holes)
    print(f"{d['lattice']}, index {d['index']:.4f}, {d['bands_below_gap']} bands below the gap, {len(d['hkl'])} coefficients")
    print(f"volume fraction of the solid {s.mean():.4f}")
    if d.get("period_over_wavelength"):
        q = d["period_over_wavelength"]
        print(f"cubic period {q:.3f} vacuum wavelengths at midgap, {1.55 * q:.2f} um for a gap at 1.55 um")
    if a.grid:
        np.savez_compressed(a.grid[1], solid=s)
        print("written", a.grid[1])
