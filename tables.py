"""Recomputes the numbers of the tables of the Supplemental Material from the stored records.

python tables.py gaps        Table S4: gaps on grids of 64, 80 and 96 points and their limit
python tables.py covering    Table S7: covering of the Brillouin zone
python tables.py time        Table S6: levels from the time domain
python tables.py slabs       Table S8 (largest transmission) and Fig. 4: transmission of slabs
python tables.py tolerance   Table S9: deviations at which the gap closes
python tables.py doubled     crystals with doubled cells: gaps on grids, plane waves at high cut-offs, mesh of the whole zone
python tables.py             all of them
"""
import collections
import glob
import json
import os
import sys

import numpy as np

from bands.rd import read

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")


def width(a, b):
    """relative width in energy and in frequency, in per cent"""
    return 200 * (b - a) / (a + b), 200 * (b**0.5 - a**0.5) / (a**0.5 + b**0.5)


def distance(a, b):
    """largest component of the difference of two Bloch vectors, up to reciprocal lattice vectors and the sign"""
    a, b = np.array(a), np.array(b)
    return min(abs(q - np.rint(q)).max() for q in (a - b, a + b))


def gaps():
    names = ["silica_1.444_G1", "index_1.52", "silica_1.444", "silica_1.444_channels", "index_1.4142", "index_1.40", "index_1.40_channels",
             "index_1.60", "index_1.70", "index_2.00", "index_2.20",
             "silica_1.444_3349_pairs", "silica_1.444_6443_pairs", "silica_1.444_11271_pairs", "silica_1.444_17764_pairs"]
    for name in names:
        rows = [r for r in read(f"{DATA}/edges/{name}.jsonl") if r["tag"] == "climbed"]
        grids = sorted({r["M"] for r in rows})
        ext = {}
        for edge, sign in (("lo", 1), ("hi", -1)):
            for m in grids:
                found = []
                for r in sorted((r for r in rows if r["edge"] == edge and r["M"] == m), key=lambda r: -sign * r["level"]):
                    if all(distance(r["k"], q["k"]) > 0.02 for q in found):
                        found.append(r)
                ext[edge, m] = found
        text = []
        for m in grids:
            e = width(ext["lo", m][0]["level"], ext["hi", m][0]["level"])[0]
            text.append(f"M={m}: {e:.3f}")
        a, b = grids[-2:]
        edges = []
        for edge, sign in (("lo", 1), ("hi", -1)):
            values = []
            for r in ext[edge, b]:
                q = min(ext[edge, a], key=lambda v: distance(r["k"], v["k"]))
                if distance(r["k"], q["k"]) < 0.03:
                    values.append(r["level"] + (r["level"] - q["level"]) * a * a / (b * b - a * a))
            if not values:  # index 2.20: the extremum moves from grid to grid, so the outermost levels are extrapolated
                x, y = ext[edge, a][0]["level"], ext[edge, b][0]["level"]
                values = [y + (y - x) * a * a / (b * b - a * a)]
            edges.append(sign * max(sign * v for v in values))
        e, f = width(*edges)
        print(f"{name:22s} energy % {', '.join(text)}, limit {e:.3f}; edges {edges[0]:.5f} {edges[1]:.5f}; frequency {f:.4f} %")



def doubled():
    data = json.load(open(f"{DATA}/edges/doubled_cells_grids.json"))
    edges = {}
    for name in ("silica_1.444_sc_416", "index_1.3388_sc_416", "silica_1.444_fcc_832", "index_1.3230_fcc_832"):
        d = data[name]
        low, high = np.array(d["lower_level"]), np.array(d["upper_level"])
        text = [f"M={m}: {width(a.max(), b.min())[1]:.4f}" for m, a, b in zip(d["grids"], low, high)]
        x = np.array(d["grids"], float) ** -2  # every level is extrapolated in 1/M^2 from all grids
        a, b = np.polyfit(x, low, 1)[1].max(), np.polyfit(x, high, 1)[1].min()
        edges[name] = low[-1].max(), high[-1].min()
        print(f"{name:22s} {len(d['bloch_vectors'])} Bloch vectors, frequency % {', '.join(text)}, limit {width(a, b)[1]:.4f}")
    data = json.load(open(f"{DATA}/edges/doubled_cells_high_cutoffs.json"))
    for name in ("index_1.3388_sc_416", "index_1.3230_fcc_832"):
        text = []
        for cut in sorted({r["cut"] for r in data[name]}):
            v = np.array([r["levels"] for r in data[name] if r["cut"] == cut])
            text.append(f"{cut} kn: {width(v[:, 0].max(), v[:, 1].min())[1]:.4f}")
        print(f"{name:22s} plane waves, frequency % {', '.join(text)}")
    z = np.load(f"{DATA}/edges/doubled_cells_zone_mesh.npz")
    for name, n in (("index_1.3388_sc_416", "416"), ("index_1.3230_fcc_832", "832")):
        g, shift = z["grid_" + n], z["waves_" + n] - z["grid_" + n]
        a, b = edges[name]
        print(f"{name:22s} mesh of the zone: {len(g)} Bloch vectors, levels inside the gap of the grid {((g > a) & (g < b)).sum()}, "
              f"bands on the wrong side {(g[:, 0] > a).sum() + (g[:, 1] < b).sum()}; plane waves minus grid, "
              f"lower level {shift[:, 0].min():.2e} to {shift[:, 0].max():.2e}, upper level {shift[:, 1].min():.2e} to {shift[:, 1].max():.2e}")


def covering():
    for path in sorted(glob.glob(f"{DATA}/covering/*.json")):
        parts = json.load(open(path))
        share = sum(1 / int(p["part"].split("/")[1]) for p in parts)
        same = len({(p["E0"], p["cut"], p["waves"], p["n"], p["R"]) for p in parts}) == 1
        print(f"{os.path.basename(path)[:-5]:22s} {parts[0]['waves']} plane waves, E0 {parts[0]['E0']:.6f}, {len(parts)} parts, share of the region "
              f"{share:.6f}, all done {all(p['done'] for p in parts)}, same settings {same}; cubes {sum(p['points'] for p in parts)}, "
              f"smallest side 1/{max(p['finest'] for p in parts)}, smaller cubes {sum(p['small'] for p in parts)}; levels next to E0 "
              f"{max(p['lo'] for p in parts):.5f} {min(p['hi'] for p in parts):.5f}")


def time():
    from time_domain.gapfit import limit, match, window
    for name in ("silica_1.444_G1", "index_1.52", "silica_1.444", "silica_1.444_channels", "index_1.4142", "index_1.40"):
        d = json.load(open(f"{DATA}/time_domain/{name}/setup.json"))
        ref = {r["k"]: r for r in json.load(open(f"{DATA}/time_domain/{name}/ref.json"))}
        runs = [json.loads(x) for p in glob.glob(f"{DATA}/time_domain/{name}/N*.jsonl") for x in open(p)]
        low, high, grid = [], [], []
        for k in sorted({r["k"] for r in runs}):
            s = sorted((r for r in runs if r["k"] == k), key=lambda r: r["N"])
            e = np.array(ref[k]["E"]) ** 0.5
            for w in np.arange(0.035, 0.02, -0.001):  # widest window whose best assignment is clearly better than the next
                f = [window(r, w) for r in s]
                found = [match(v, e) for v in f]
                if all(second > 1.5 * best for _, best, second in found):
                    break
            else:
                raise SystemExit(f"{name}: the band numbers are not unique")
            first = [ref[k]["first"] + q[0] for q in found]
            a, b = max(first), min(x + len(v) for x, v in zip(first, f))
            m = np.array([v[a - x:b - x] for x, v in zip(first, f)])
            g = limit([r["N"] for r in s], m)[0]
            i = d["n"] - a
            low.append(g[i] ** 2)
            high.append(g[i + 1] ** 2)
            j = d["n"] - ref[k]["first"]
            grid.append(ref[k]["E"][j:j + 2])
        print(f"{name:22s} time domain {max(low):.5f} {min(high):.5f}; grid program {max(q[0] for q in grid):.5f} {min(q[1] for q in grid):.5f}")


def slabs():
    for name in ("silica_1.444_G1", "index_1.52", "silica_1.444"):
        r = json.load(open(f"{DATA}/slabs/{name}.json"))[-1]  # finest grid
        f, gap = np.array(r["f"]), r["gap"]
        inside = (f > gap[0]) & (f < gap[1])
        mid = abs(f - sum(gap) / 2).argmin()
        for cells, t in zip(r["L"], np.array(r["largest"])):
            print(f"{name:22s} {cells} cells: largest transmission, minimum in the shaded interval {t[inside].min():.1e}, at its centre {t[mid]:.1e}")


def tolerance():
    for name in ("silica_1.444_G1", "index_1.52", "silica_1.444"):
        for path in sorted(f"{DATA}/tolerance/{name}_{x}.jsonl" for x in ("rough", "strain", "voxel")):
            table = collections.defaultdict(dict)
            for r in read(path):
                table[r["kind"]][r["amp"]] = r["g"]
            for kind, v in sorted(table.items()):
                x = np.array(sorted(v))
                g = np.array([v[q] for q in x])
                if kind.startswith("voxel"):  # amplitudes are multiples of the fixed width across the axis
                    x = x * float(kind.split(":")[2])
                zero = [x[i] - g[i] * (x[i + 1] - x[i]) / (g[i + 1] - g[i]) for i in range(len(x) - 1) if g[i] * g[i + 1] < 0]
                print(f"{name:22s} {kind:14s} gap closes at {np.round(zero, 2).tolist()}")


if __name__ == "__main__":
    todo = dict(gaps=gaps, doubled=doubled, covering=covering, time=time, slabs=slabs, tolerance=tolerance)
    for job in sys.argv[1:] or todo:
        print(f"== {job}")
        todo[job]()
