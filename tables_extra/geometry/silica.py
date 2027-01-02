"""Geometry of the silica crystals with 208 bands (3349 and 23726 coefficients) and with 416 bands (Sec. "Tolerances" of the
Supplemental Material). Run from the root of the package; needs scikit-image for the surface:

python tables_extra/geometry/silica.py                       all crystals, a few minutes each
python tables_extra/geometry/silica.py --only silica_1.444_sc_416
"""
import argparse

import numpy as np
from scipy.spatial import cKDTree
from skimage.measure import marching_cubes, mesh_surface_area

from table_s1 import ROOT, edt, level, load, passage, surface, thinner

GAP = {"silica_1.444": 0.00310, "silica_1.444_G1": 0.00375, "doubled_cells/silica_1.444_sc_416": 0.0052}     # relative width in frequency

p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("--grid", type=int, default=192)
p.add_argument("--only")
a = p.parse_args()
n = a.grid
for name, gap in GAP.items():
    if a.only and a.only != name.split("/")[-1]:
        continue
    d = load(ROOT / "crystals" / f"{name}.json")
    L = level(d, n)
    f = (L > 0).mean()
    v, t, _, _ = marching_cubes(np.pad(L, (0, 1), mode="wrap"), 0.0)
    area = mesh_surface_area(v, t) / n**2
    mean = 1 + (d["index"] ** 2 - 1) * f
    drift = gap / ((d["index"] ** 2 - 1) / 2 / mean * area)     # displacement of the whole surface that shifts the gap by its width
    print(f"{name}: volume fraction {f:.4f}, mean permittivity {mean:.4f}, surface per volume {area:.2f}/a, drift {100 * drift:.3f} % of a"
          f" = {1550 * d['period_over_wavelength'] * drift:.1f} nm at 1.55 um", flush=True)
    pad = int(0.09 * n) + 1
    tree = cKDTree(surface(np.pad(L, pad, mode="wrap"), -pad / n, 1 / n), balanced_tree=False, compact_nodes=False)
    e = edt(L > 0, n)
    thin = [100 * thinner(L, e, tree, t)[0] for t in (0.05, 0.03)]
    bcc = d["lattice"] == "bcc"
    print(f"  passage solid {passage(L, e, tree, bcc)[0]:.4f} a, air {passage(-L, edt(L <= 0, n), tree, bcc)[0]:.4f} a; "
          f"share of the solid thinner than 0.05 a {thin[0]:.2f} %, than 0.03 a {thin[1]:.2f} %", flush=True)
