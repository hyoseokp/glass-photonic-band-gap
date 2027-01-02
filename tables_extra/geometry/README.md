# Tables S1 and S2 (geometry of the crystals, best crystals of the other lattices)

These programs recompute Tables S1 and S2 of the Supplemental Material. The silica columns of Table S1 are those of version 1 of the article (`silica_1.444` without and with channels). Run them from the top folder of the package. They need numpy, scipy and the package's `crystals/`, `data/`, `tables.py` and `bands/`. No GPU is needed.

## Files

- `table_s1.py`: computes every row of Table S1 and prints the published value alongside.
- `silica.py`: passages, thin parts, surface per volume and drift of the surface for the silica crystals with 208 and 416 bands (output in `records/silica.txt`). It also needs scikit-image.
- `table_s2.py`: computes every column of Table S2 and prints the published value alongside.
- `make_channels.py`: computes the centers and directions of the channels that open the closed bubbles. It needs PyTorch (CPU).
- `records/closing_levels.jsonl`: the intermediate records used for n_c in Table S2. It holds the levels on each grid, the Bloch vectors and the stored slopes of 12 crystals, that is, all except bcc N=208. For N=28, 40, 44, 96 and 118 it also contains the levels at the vectors found again at a lower refractive index (`shifted`).

## Commands

```
python tables_extra/geometry/table_s1.py --quick                # without lengths and thin parts, about 30 s
python tables_extra/geometry/table_s1.py                        # grid 192^3, 1 to 2.5 min per column
python tables_extra/geometry/table_s1.py --only index_1.4142    # one column
python tables_extra/geometry/table_s2.py                        # about 30 s
python tables_extra/geometry/table_s2.py --slopes --only fcc_12 # recomputes the slopes with plane waves, 10 s to 2 min per crystal, needs PyTorch
python tables_extra/geometry/make_channels.py crystals/search_format/silica_1.444.jsonl .03 OUT.json
python tables_extra/geometry/make_channels.py crystals/search_format/index_1.40.jsonl .02 OUT.json
```

The times are for 2 threads.

## Results for Table S1 (grid 192^3)

All rows except those for the passages and the thin parts agree with the published values in all five columns. The remaining rows are listed below as computed value / published value:

| | 1.52 | silica | silica, channels | 1.4142 | 1.40 |
|---|---|---|---|---|---|
| solid passage (a) | 0.0742 / 0.074 | 0.0668 / 0.067 | 0.0668 / 0.067 | 0.0648 / 0.065 | 0.0674 / 0.067 |
| air passage (a) | 0.1132 / 0.113 | 0.0959 / 0.096 | 0.0959 / 0.096 | 0.1014 / 0.102 | 0.0953 / 0.096 |
| parts thinner than 0.05a (%) | 1.10 / 1 | 3.30 / 3 | 3.33 / 3 | 2.28 / 2 | 2.78 / 3 |
| parts thinner than 0.03a (%) | 0.05 / <0.1 | 0.23 / 0.2 | 0.28 / 0.2 | 0.16 / 0.2 | 0.19 / 0.2 |

- Three values differ in the last digit. For the air passage, the differences at 1.4142 and 1.40 are 0.0006a and 0.0007a, within the error of 0.001a stated in the table. The 0.03a value for silica with channels is 0.28%, slightly larger than the published 0.2%.
- Two columns were checked on a 256^3 grid. The air passage at 1.4142 is 0.1013a, and the parts thinner than 0.03a are 0.26% for silica with channels and 0.14% for 1.4142 (the published value is 0.2% for both). The computational error of the thin parts is about 0.03%.
- G_max/2k_n is the value for the longest vector in the list. For the 1.4142 crystal the program prints 1.036, whereas the 1.06 in the table is the selection limit. There are 479 vector pairs within the limit of 1.06, the same as in the list.
- Passages: using the grid points alone gives values that are 0.001 to 0.004a too small. The program therefore recomputes the narrowest place on a local grid with a spacing of 0.0005a.
- This program reorganizes into one the several programs that were used to make the table. The passages and the thin parts have the same definitions as in the original programs but a different implementation.

## Results for Table S2

All values of the 13 crystals agree to the published digits.

- n_c: this is the refractive index at which the gap, extrapolated in 1/M^2 for each level, goes to zero along the stored slope. For N=28, 40, 44, 96 and 118 it is the value obtained by joining the levels at two refractive indices with a straight line (1.9392, 1.6977, 1.7733, 1.5738, 1.4979).
- The k_0 of the shell is computed from the center of the extrapolated gap. The `period_over_wavelength` in `crystals/other_band_numbers/` is the value before extrapolation and is therefore up to 0.6% larger. With that value, fcc 168 (229 pairs) and bcc 26 (28 pairs) would differ from the table.
- Slopes: for 12 crystals the recomputed values equal the stored values. The stored value of 11 for bcc 208 comes from a note in the records. The 44 vectors of `data/edges/index_1.40.jsonl` give 13.6, and n_c is then 1.3929 instead of 1.3912; both round to 1.39.

## How to regenerate the records

The grid levels in `records/closing_levels.jsonl` were computed on a GPU with `bands/verify2.py` (for the form of the command, see the silica example in `docs/REPRODUCE.md`). For the levels in `shifted`, the whole zone was first scanned again with plane waves at the lower refractive index. The levels were then computed at the vectors that limit the gap, with a separate CPU program (not in the package) that uses the same grid operator as `bands/mp.py`. Five checks made by running `bands/mp.py` on a CPU (four for sc 28, one for sc 96) agree to within 0.00001; the others were not rerun. In `shifted`, some levels on the side that does not limit the gap are less converged (the difference from `levels` is at most 0.003). Replacing one such value of sc 96 with the value in `levels` leaves n_c unchanged. The package contains no program that runs the scan at the lower refractive index in one step.

## Channels

The output of `make_channels.py` agrees in every digit with the centers and directions in `crystals/search_format/channels_*.json`. The volume removed in silica is 0.096% of the cell. The band calculation for the crystals with channels is done by `bands/channel.py` and is not run here.
