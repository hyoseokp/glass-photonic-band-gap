"""Rows of Table S4 (separate check) from the stored records.

python table_s4.py            records/
python table_s4.py FOLDER     results of a new calculation with the same file names
Grid program: grids of 48, 64 and 96 points, every Bloch vector extrapolated in 1/M^2.
"""
import json, os, sys
import numpy as np
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "records")
load = lambda f: json.load(open(os.path.join(D, f), encoding="utf-8"))
rel = lambda a, b: 200 * (b - a) / (a + b)
freq = lambda g_lo, g_hi: rel(g_lo**0.5, g_hi**0.5)
MS = (48, 64, 96)
PRINTED = {"f152b": ("Index 1.52", "0.6708 0.6826 1.73 0.87"), "f1444b": ("Silica, 1.444", "0.7050 0.7095 0.64 0.32"),
           "f1400b": ("Index 1.40", "0.7271 0.7279 0.11 0.06")}


def levels(t):
    """{(edge, k): {M: energy}}. The states are labelled by the position of the gap known from the dense runs (ref_*.json).
    Six-band runs next to Gamma are not reliable for the lower edge and are replaced by the twelve-band runs of final.json."""
    ref = {(x["edge"], tuple(x["k"])): (x["E"][1] + x["E"][2]) / 2 for x in load(f"ref_{t}.json")}
    r = load(f"it_{t}.json")
    ks = {}
    for M in MS:
        q = [x for x in r if x["M"] == M]
        mid = lambda x: ref[x["edge"], tuple(x["k"])]
        shift = np.median([mid(x) - (x["all"][2] + x["all"][3]) / 2 for x in q])
        for x in q:
            if x["edge"] == "lower" and np.linalg.norm(x["k"]) < 0.01:
                continue
            a = np.append(x["all"], 9)
            i = int((a < mid(x) - shift).sum())
            ks.setdefault((x["edge"], tuple(x["k"])), {})[M] = a[i - 1] if x["edge"] == "lower" else a[i]
        for x in load("final.json"):
            if x["kind"] == "second" and x["tag"] == t and x["M"] == M:
                a = np.array(x["all"])
                ks.setdefault(("lower", tuple(x["k"])), {})[M] = a[int(np.argmax(np.where(a[:-1] > 0.70, np.diff(a), 0)))]
    return {k: v for k, v in ks.items() if len(v) == len(MS)}


def edges(ks, f):
    return max(f(v) for (e, k), v in ks.items() if e == "lower"), min(f(v) for (e, k), v in ks.items() if e == "upper")


def limit(use):
    x = np.array(use, float) ** -2
    return lambda v: np.polyfit(x, [v[m] for m in use], 1)[1]


def dense(rows, name):
    for N in sorted({x["N"] for x in rows}):
        q = [x for x in rows if x["N"] == N]
        lo, hi = max(x["E"][0] for x in q), min(x["E"][1] for x in q)
        print(f"   {name}, {N:4d} plane waves ({len(q):2d} k): {lo:.5f} {hi:.5f}  gap {rel(lo, hi):.3f} %")


final = load("final.json")
big = {"f152b": load("big_f152b.json"), "f1444b": load("big_f1444b.json"),
       "f1400b": [dict(x, method="fff", E=x["E"] if x["edge"] == "lower" else [0, x["E"][1]]) for x in final if x["kind"] == "dense"]}
gap = {}
for t, (name, printed) in PRINTED.items():
    ks = levels(t)
    lo, hi = edges(ks, limit(MS))
    gap[t] = rel(lo, hi), freq(lo, hi)
    print(f"{name}: E_N {lo:.5f}  E_N+1 {hi:.5f}  gap {gap[t][0]:.3f} % (energy) {gap[t][1]:.3f} % (frequency)   printed {printed}")
    for M in MS:
        a, b = edges(ks, lambda v: v[M])
        print(f"   grid {M} ({len(ks)} k): {a:.5f} {b:.5f}  gap {rel(a, b):.3f} %")
    for use in ((64, 96), (48, 96)):
        a, b = edges(ks, limit(use))
        print(f"   limit from grids {use}: {a:.5f} {b:.5f}  gap {rel(a, b):.3f} %")
    for me in ("fff", "hcs"):
        dense([x for x in big[t] if x["method"] == me], me)

# channels: change of the gap at the same Bloch vectors, as the programs returned the two states next to the gap
def change(with_, without, same):
    q = [(x, next(y for y in without if y["k"] == x["k"] and y[same] == x[same] and y["edge"] == x["edge"])) for x in with_]
    g = []
    for j in (0, 1):
        lo = max(p[j]["E"][0] for p in q if p[j]["edge"] == "lower")
        hi = min(p[j]["E"][1] for p in q if p[j]["edge"] == "upper")
        g.append(rel(lo, hi))
    return len(q), g


print("Silica with channels: change of the gap")
d = []
for text, a, b, same in (("grid 64", "it_f1444ch.json", "it_f1444b.json", "M"), ("1350 plane waves", "big_f1444ch.json", "big_f1444b.json", "N")):
    n, g = change(load(a), load(b), same)
    d.append(g[0] - g[1])
    print(f"   {text} ({n} k): with {g[0]:.4f} %, without {g[1]:.4f} %, change {d[-1]:+.4f}")
m = round(float(np.mean(d)), 2)
print(f"   gap {gap['f1444b'][0] + m:.3f} % (energy) {(gap['f1444b'][0] + m) / 2:.3f} % (frequency)   printed 0.61 0.31")
