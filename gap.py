"""Levels N and N+1 at the Bloch vectors that limit the gap, with dense plane waves on the CPU.

python gap.py crystals/silica_1.444.json            1000 plane waves, a few minutes at most
python gap.py crystals/index_1.52.json --waves 700

This is a quick test with the separate program of Sec. IV of the Supplemental Material (independent/planewaves.py). It
looks at a few Bloch vectors only and does not search the Brillouin zone. The levels fall slowly with the number of
plane waves; the published gaps come from the grid program, extrapolated (python tables.py gaps).
"""
import argparse
import json
import time

import numpy as np

from independent.planewaves import Crystal

p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("crystal")
p.add_argument("--waves", type=int, default=1000)
p.add_argument("--grid", type=int, default=160, help="points per primitive edge for the Fourier coefficients")
a = p.parse_args()
t = time.time()
d = json.load(open(a.crystal, encoding="utf-8"))
if not d.get("limiting_bloch_vectors"):
    raise SystemExit("no Bloch vectors are stored for this crystal")
c = Crystal(a.crystal, M=a.grid, mm=min(40, a.grid // 2 - 1))
n = d["bands_below_gap"]
print(f"volume fraction {c.fill:.4f}, {a.waves} plane waves; energies in units of (c0 kn)^2")
low, high = [], []
for k in d["limiting_bloch_vectors"]:
    e = c.bands(2 * np.pi * np.array(k), a.waves, lo=n, hi=n + 1) / c.kn2
    low.append(e[0])
    high.append(e[1])
    print(f"k = {np.round(k, 4).tolist()} 2pi/a: level {n} {e[0]:.5f}, level {n + 1} {e[1]:.5f}")
g = 2 * (min(high) - max(low)) / (min(high) + max(low))
print(f"gap between these Bloch vectors {100 * g:.3f} % in energy, {50 * g:.3f} % in frequency, {time.time() - t:.0f} s")
