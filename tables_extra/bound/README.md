# Tables S9 and S10 of version 1

This folder recomputes Table S9 (contrast, upper bound and scattering of the three crystals) and Table S10 (scalar structures with M bands in each direction) of the Supplemental Material of version 1 of the article. No GPU is needed. The programs require numpy and scipy.

## Commands

Run the commands from the top-level folder of the repository.

```bash
python tables_extra/bound/table_s9.py                # all three crystals, about 1 minute (2 threads)
python tables_extra/bound/table_s9.py --only 1.444   # one crystal (1.52, 1.444, 1.40)
python tables_extra/bound/table_s10.py               # about 20 seconds
```

The output lists the computed value, the rounded value and the value printed in the paper. Entries that differ are marked `differs`. The last line gives the number of entries that differ.

## Files

- `table_s9.py`: This program uses `index_1.52.json`, `silica_1.444.json` and `index_1.40.json` in `crystals/`.
- `integrals.py`: This file contains the integral of Eq. (lcount). The inner integral is evaluated analytically.
- `table_s10.py`: This program uses `axis` from `bound/comb.py`. The maximization over s is continuous.

## Rows of Table S9

| Row | Function | Settings |
|---|---|---|
| c_e, c_i, 1-rho, q, mean k0/\|G\| | `counting` | 192^3 points in the primitive cell, two-valued permittivity |
| index ratio, Eq. (elem) | `counting` | direct substitution into the equation |
| Eq. (lcount) | `counting` | 2d/g = 0.3, 0.4, 0.5, 0.6 |
| Eq. (resid) | `trial` | 64^3 points, tau = 0.7 w, 24 directions, 2 polarizations |
| Calculated gap | `counting` | computed from the energies of the two gap edges |
| k0 l_s, l_s/lambda | `freepath` | 160^3 points, two-valued permittivity |

The energies of the two gap edges are values written in the program. They are identical to the limiting values printed by `python tables.py gaps`. The bands are not recomputed here.

## Verified results

- Table S9: All 39 entries agree with the printed values.
- Table S10: All 32 entries agree with the printed values.

## Notes

- The directions for Eq. (resid) are 24 directions distributed evenly over the sphere. The Supplement states that random directions and polarizations are used. Another program (not included here) that uses random directions gives 14.86, 11.91, 10.54 % for 16 directions at 64^3 points, 14.87, 11.93, 10.57 % for 80 directions, and 14.83, 11.92, 10.55 % for 40 directions at 96^3 points. The statistical error is about 0.05 %. Depending on the choice of directions, the last digit can differ by 0.1 % from the printed 14.9, 11.9, 10.6 %.
- If the integral of Eq. (lcount) is evaluated by a coarse numerical integration (truncated at a large energy), the results are 30.4, 25.5, 23.0 %, which are smaller by about 0.1 %. Here the inner integral is analytic, and truncation has no effect.
- If the permittivity is averaged in the voxels at the surface, the mean free path increases by 0.3 to 0.5 %, and k0 l_s for light becomes 22.6, 28.2, 31.4. The printed values were computed with the two-valued permittivity.
- Only bcc crystals are supported.
