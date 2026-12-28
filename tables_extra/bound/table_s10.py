"""Table S10 of the Supplemental Material: scalar structures with M bands per direction at the largest g/c^2.

python table_s10.py
"""
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize_scalar

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "bound"))
from comb import axis  # bound/comb.py

PRINTED = {1: ("0.116", "2.14", "36.2", "0.079"), 2: ("0.097", "1.37", "19.7", "0.105"), 3: ("0.087", "1.06", "13.2", "0.118"), 5: ("0.078", "0.764", "7.63", "0.131"),
           10: ("0.071", "0.502", "3.58", "0.142"), 20: ("0.067", "0.338", "1.70", "0.149"), 40: ("0.065", "0.232", "0.819", "0.153"), 80: ("0.064", "0.161", "0.401", "0.155")}


def r(M, s):
    """contrast c, relative width g in energy, relative width in frequency"""
    m, v = axis(M, s); E = M - .5 - 3 * m; w = 1 - 6 * s; c = (3 * (v - m * m))**.5 / E; g = w / E
    return c, g, g / (1 + np.sqrt(max(1 - g * g / 4, 0)))


if __name__ == "__main__":
    bad = 0
    print("  M        s        c   width(%)  width/c^2 | rounded | printed")
    for M in PRINTED:
        t = time.time()
        o = minimize_scalar(lambda s: -r(M, s)[1] / r(M, s)[0]**2, bounds=(.05, .14), method="bounded", options=dict(xatol=1e-5))
        c, g, f = r(M, o.x); x = (o.x, c, 100 * f, f / c**2)
        p = PRINTED[M]; q = tuple("%.*f" % (len(b.split(".")[1]), a) for a, b in zip(x, p)); bad += sum(a != b for a, b in zip(p, q))
        print("%3d %8.5f %8.5f %10.5f %10.5f |" % ((M,) + x), *q, "|", *p, "" if p == q else "  differs", "  %.0f s" % (time.time() - t), flush=True)
    print("entries that differ from the table:", bad)
