# Table S5 (Separate check): two independent programs and the calculation records

The programs use `independent/planewaves.py` and the files in `crystals/`. They need only numpy and scipy, and they run on the CPU alone. Run all commands in this folder.

## Printing the table and short tests

```
python table_s4.py          # prints the rows of Table S5 from the records (records/), a few seconds
python compare.py           # compares the two programs at one Bloch vector, about 20-40 s with 2 threads
python fc_ittest.py         # compares the grid program with the exact solution of a layered crystal, about 1 min with 2 processes
python fc_test.py           # tests the plane-wave program (uniform medium, layered crystal, diamond lattice), about 7 min with 8 threads
```

The table below lists the output of `table_s4.py` (the 1/M^2 limit of the 48, 64 and 96 grids) and the printed values.

| | E_N | E_N+1 | Energy gap (%) | Frequency gap (%) | Printed values |
|---|---|---|---|---|---|
| Index 1.52 | 0.67087 | 0.68260 | 1.733 | 0.867 | 0.6708, 0.6826, 1.73, 0.87 |
| Silica, 1.444 | 0.70502 | 0.70955 | 0.640 | 0.320 | 0.7050, 0.7095, 0.64, 0.32 |
| Silica with channels | | | 0.610 | 0.305 | 0.61, 0.31 |
| Index 1.40 | 0.72707 | 0.72789 | 0.112 | 0.056 | 0.7271, 0.7279, 0.11, 0.06 |

- E_N for index 1.52: the limit of the three grids is 0.67087 (0.6709 when rounded), and the limit of the 64 and 96 grids alone is 0.67082 (printed value 0.6708). The difference is smaller than the estimated error of 0.0003.
- Crystal with channels: the change of the gap at the same Bloch vectors is -0.0303 (grid 64) and -0.0317 (1350 plane waves). The result in the table is the gap of silica plus this value, -0.03.
- In the grid-64 calculation of the crystal with channels, Gamma was calculated with 6 bands and is not a reliable point. The point that sets the change of the gap is (0.4375, 0.4375, 0.4375), not Gamma.

## Files

| File | Content |
|---|---|
| `fc_it.py` | Grid program: voxel-averaged tensor, block Davidson iterative solver |
| `fc_lib.py` | Link to `independent/planewaves.py` of the package, short names of the crystals, result folder |
| `fc_save.py` | Calculation of the Fourier coefficients on a 256^3 grid |
| `fc_scan.py`, `fc_runscan.py` | Direct calculation over the whole zone (regular grid, random points, neighborhoods of symmetry points) |
| `fc_kp.py` | Search of the whole zone with an effective matrix model |
| `fc_refine.py` | Refinement of the extrema |
| `fc_big.py` | Calculation with up to 3000 plane waves (shift-invert Lanczos) |
| `fc_big2.py`, `fc_big3.py` | Calculation on the 48, 64 and 96 grids (one after another / with several processes) |
| `fc_top.py`, `fc_top2.py` | Selection of the most important points to pass to the next step |
| `fc_final.py` | 12-band calculation near Gamma, plane-wave calculation for index 1.40 |
| `fc_test.py`, `fc_ittest.py`, `compare.py` | Tests |
| `records/` | Results (json, npz) and outputs (log) on which the table is based |

Names: `f152` = index 1.52, `f1444` = silica, `f1400` = index 1.40, `f1444ch` = silica with channels. A trailing `b` marks the final Fourier coefficients. `edge` is lower (E_N) or upper (E_N+1), the unit of `k` is 2pi/a, and the unit of energy is (c0 kn)^2.

Records: `scan_*` are the direct calculations, `kp_*` the effective matrix model, `ref_*` the refined extrema, `it_*` the grid program, `big_*` the plane waves, `tk_*`, `tl_*` and `top_*` the selected points, and `final.*` the results of `fc_final.py`.

## Recalculation

New results are saved in `work/` (this can be changed with the environment variable `CHECK_DIR`). `CHECK_PROCS` is the number of processes (default 8), and `OMP_NUM_THREADS` is the number of threads for `fc_big.py` and `fc_big2.py` (default 8). `fc_big.py` and `fc_big2.py` skip points that are already in an existing result file.

```
python fc_save.py                                        # 4 coefficient files, 60 MB each
python fc_runscan.py f152b 600 fff 20 400                # 1807 points, recorded time 554 s
python fc_kp.py f152b  500 fff 14 8 12                   # 286288 points, recorded time 75 s
python fc_kp.py f1444b 700 fff 16 8 16                   # 690 x 617 = 425730 points, recorded time 339 s
python fc_kp.py f1400b 700 fff 16 8 16                   # same number, recorded time 351 s
python fc_refine.py f152b  kp_f152b.npz  1000 fff 16 ref_f152b.json
python fc_refine.py f1444b kp_f1444b.npz 1350 fff 12 ref_f1444b.json
python fc_refine.py f1400b kp_f1400b.npz 1000 fff 16 ref_f1400b.json

python fc_big2.py f152b  ref_f152b.json  it_f152b.json  48 12 12
python fc_big2.py f1444b ref_f1444b.json it_f1444b.json 48 12 12
python fc_big3.py f1400b ref_f1400b.json it_f1400b.json 48 12 12
python fc_top2.py it_f152b.json  tk_f152b.json  48 4
python fc_top2.py it_f1444b.json tk_f1444b.json 48 4
python fc_top2.py it_f1400b.json tk_f1400b.json 48 4
python fc_big2.py f152b  tk_f152b.json  it_f152b.json  64,96 4 4
python fc_big2.py f1444b tk_f1444b.json it_f1444b.json 64,96 4 4
python fc_big3.py f1400b tk_f1400b.json it_f1400b.json 64,96 4 4
python fc_final.py

python fc_top2.py it_f152b.json tl_f152b.json 96 3
python fc_big.py f152b tl_f152b.json big_f152b.json fff 1000,1500,2700 3 3
python fc_big.py f152b tl_f152b.json big_f152b.json hcs 1000,1500,2700 3 3
python fc_big.py f1444b ref_f1444b.json big_f1444b.json fff 1350,2100 12 12
python fc_top.py big_f1444b.json f1444b fff top_f1444b.json 6
python fc_big.py f1444b top_f1444b.json big_f1444b.json fff 3000 6 6
python fc_big.py  f1444ch ref_f1444b.json big_f1444ch.json fff 1350 12 12
python fc_big2.py f1444ch tk_f1444b.json  it_f1444ch.json  64 4 4 channels

python table_s4.py work
```

To start from an intermediate step, copy the needed `ref_*.json`, `tk_*.json`, `tl_*.json` and `top_*.json` from `records/` to `work/`. Do not copy `it_*` and `big_*`, because the calculations would then be skipped.

No record of the original commands remains. The arguments above were reconstructed from the outputs and the result files. The last two arguments of `fc_kp.py` (8 divisions, and half the number of bands, 12 or 16) were confirmed by the number of subpoints, 617, and by recalculating recorded points. For `fc_big*.py`, the selected points were confirmed to be the same set of points as in the records.

## What was tested

- `table_s4.py`: it was run in full.
- `fc_save.py`: it was run for all four files. In all arrays of the four files, the largest difference from the original coefficients is 2e-16.
- `compare.py`: for silica at k = (-0.0779, -0.3982, 0.3989), E_208 and E_209 are 0.70660 and 0.71500 with 1000 plane waves (fff), 0.70374 and 0.71179 on grid 48, and 0.70169 and 0.71024 in the limit of grids 32 and 48. The recorded grid-48 values are 0.70372 and 0.71179. At these small sizes the two programs differ by about 0.7 %, and the difference decreases as the number of plane waves grows.
- In the records, the difference between 2700-3000 plane waves (fff) and the grid limit is 0.06-0.11 % at the same Bloch vector. The difference in the gap is at most 0.01 percentage points.
- `fc_ittest.py`: it was run in full. For the bands next to the gap (40, 41 and 50, 51), the largest relative difference from the exact solution is 8.4e-5 (1/M^2 limit).
- `fc_big.py`, `fc_big2.py`, `fc_big3.py`, `fc_final.py`: they were run at 1-2 points with 1000-1350 plane waves and on grid 48. `fc_big2.py` was also run on grid 64 at 2 points each (index 1.52, silica with channels). The energies of the two states next to the gap agree with the records to about 2e-6 (6e-6 for E_209 of the crystal with channels, at a point that does not set the gap). For `fc_final.py`, the work function was run on grid 48, and the main program was checked only for operation, with a copy of reduced size (grid 32, 400-600 plane waves). For the 12 bands near Gamma at index 1.40, one band far from the gap differed from the record in one run (0.72654, record 0.72830), and all 12 agreed in another run. E_208 and E_209 had the same values in both runs.
- `fc_runscan.py`, `fc_kp.py`, `fc_refine.py`: they were run with 300 plane waves and a 4^3 grid. The model of `fc_kp.py` agrees with the recorded points to within 2e-7.
- `fc_test.py`: it was run through the uniform medium and the layered crystal. The values for the layered crystal agree with the records, and the error for the uniform medium is at most 1e-14. The diamond lattice was not run.
- The full recalculation, the calculations on grid 96 and the calculations with 2100-3000 plane waves were not repeated with the programs in this folder.

## Notes

- `scan_f152.npz` is a record calculated with the Fourier coefficients of an earlier stage (solid fraction 0.383357, final 0.383273). With the final coefficients, the energies at two points are higher by about 5e-5.
- The 6-band calculation near Gamma can miss states or give wrong states. `table_s4.py` replaces these points with the 12-band results in `final.json`.
- The direct calculations at 690 points for silica and index 1.40 are not in a separate file but in the array `W` of `kp_*.npz` (bands N-1..N+2 at each center point).
- The second program of Table S5 (grid, iterative solver) is `fc_it.py` in this folder.
