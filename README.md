# Complete photonic band gap in silica glass

[![arXiv](https://img.shields.io/badge/arXiv-2612.41370-b31b1b.svg)](https://arxiv.org/abs/2612.41370)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25601298.svg)](https://doi.org/10.5281/zenodo.25601298)

Crystals, code and data for the article of this title by Hyoseok Park and Yeonsang Park, Department of Physics, Chungnam National University, Daejeon, Republic of Korea ([arXiv:2612.41370](https://arxiv.org/abs/2612.41370)).

In a complete photonic band gap light cannot propagate in any direction, whatever its polarization. The lower the refractive index of the material, the harder it is to open such a gap. This repository holds crystals of silica (index 1.444 at a wavelength of 1.55 &mu;m) and air for which we calculate a complete gap, the widest ones 0.52% in frequency (`doubled_cells/`), and crystals with gaps at other indices between 1.323 and 2.5. Enlarging the unit cell lowers the index at which a complete gap opens, down to 1.323, about the index of ice. The lowest index for which a complete gap had been calculated before is 1.547 ([A. Itin, arXiv:2611.32789](https://arxiv.org/abs/2611.32789)).

The silica crystal of Figs. 1, 2 and 4 of the article (version 3) is `silica_1.444_G1.json`, with a gap of 0.375%; the crystals of Fig. 3 are in `doubled_cells/`. Version 1 describes `silica_1.444.json`, with a gap of 0.31%, from which the present crystal descends. Both crystals and their calculations are kept here.

All results for the crystals are numerical. No crystal has been made, and absorption is neglected in the calculations of bands and slabs.

Version 1 of the article also derives an upper bound on the gap width at weak contrast. The core of this proof, for scalar waves and for light, is formalized in Lean 4 and compiles without `sorry`. [`lean/`](lean) contains the proof and lists what is proved and what is assumed.

<p align="center"><img src="docs/images/silica_cell.png" width="380" alt="One cubic cell of the silica crystal G1"></p>

One cubic cell of the silica crystal `silica_1.444_G1.json`. *a* is the period, &lambda; the vacuum wavelength at midgap.

![Levels near the gap and density of states for silica](docs/images/band_gaps.png)

Levels near the gap along lines in the Brillouin zone, and the density of states (DOS) divided by that of a homogeneous medium with equally many states below the gap, for the same crystal. The complete gap is shaded. The levels shown, calculated with plane waves at a cut-off of 2.3 *k*<sub>n</sub>, are about 0.4% too high in frequency, and the shaded gap between them is 0.30% wide. The number 0.375% is the limit of fine grids.

![Light beam on a slab of the silica crystal below the gap and at the gap](docs/images/beam.png)

Intensity of a light beam that falls from the upper left on a slab of 16 cells of the crystal `silica_1.444_G1.json` (between the dashed lines), at a frequency 1.7% below the center of the complete gap (top) and at its center (bottom), calculated with TorchFDTD.

## The crystals

| file in [`crystals/`](crystals) | index | bands below the gap | gap in frequency | period *a*/&lambda; |
|---|---|---|---|---|
| **`silica_1.444_G1.json`** | 1.444 | 208 | **0.375%** | 3.10 |
| `silica_1.444.json` | 1.444 | 208 | 0.310% | 3.09 |
| the same with `channels_silica_1.444.json` | 1.444 | 208 | 0.291% | 3.09 |
| `index_1.52.json` | 1.52 | 136 | 0.836% | 2.62 |
| `index_1.4142.json` | 1.4142 | 208 | 0.091% | 3.12 |
| `index_1.40.json` | 1.40 | 208 | 0.049% | 3.13 |
| the same with `channels_index_1.40.json` | 1.40 | 208 | 0.044% | 3.13 |
| `index_1.48.json` | 1.48 | 136 | 0.442% | 2.67 |
| `index_1.45.json` | 1.45 | 136 | 0.168% | 2.69 |
| `index_1.60.json` | 1.60 | 136 | 1.50% | 2.54 |
| `index_1.70.json` | 1.70 | 136 | 2.21% | 2.46 |
| `index_2.00.json` | 2.00 | 136 | 4.80% | 2.26 |

The widths are limits for an infinitely fine grid. Two crystals of index 1.40 and 1.4142 that were optimized further, with wider gaps, are in `more_coefficients/` (see below). The grid records of `index_1.45.json` and `index_1.48.json` are not included. The lattice of these crystals is body-centered cubic. The gaps of `index_2.20.json` and `index_2.50.json` (about 6.6% and 8.8%) were calculated at fixed Bloch vectors and are not final. `other_band_numbers/` holds the best crystals found with other lattices and numbers of bands (Fig. 1(d) of the article). The index in these files is close to the one at which the gap closes, and the gaps are narrow; for `fcc_12` and `fcc_30` the extrapolated width is slightly negative, −0.04% and −0.03%. `two_bands/` holds the diamond-like crystals with two bands below the gap. `more_coefficients/` holds four silica crystals for which the optimization was continued with 3349, 6443, 11271 and 17764 coefficients. Their gaps are 0.310%, 0.306%, 0.298% and 0.293%. `index_1.40_23726_pairs.json` and `index_1.4142_23726_pairs.json` there are crystals with 208 bands and 23726 coefficients, optimized further at these indices. Their gaps are 0.067% and 0.148%, calculated with 104,000 plane waves at the outermost extrema of a search of the whole zone (`data/edges/reoptimized_208_plane_waves.json`). The scripts of Figs. 1(e) and 3(a) in `figures/` use them. Version 3 of the article shows `index_1.40.json` and `index_1.4142.json` at these indices, with 0.049% and 0.091%. The covering of the zone was not calculated for them. The file `silica_1.444_11271_pairs_continued.json` is the silica crystal after the first stage of the optimization that led from `silica_1.444.json` to `silica_1.444_G1.json`. `more_bands/` holds four silica crystals with 328, 424 and 444 bands below the gap. Their gaps, calculated with plane waves at a cut-off of 2.6 *k*<sub>n</sub>, are 0.08 to 0.10%.

`silica_1.444_G1.json` has 23726 coefficients. The optimization was continued from `silica_1.444.json` in two stages, with all components up to 3.0 and then 3.85 times 2*k*<sub>n</sub>, where *k*<sub>n</sub> is the radius of the sphere that holds 208 free states per primitive cell. The width is the limit of grids with up to 176 points per edge at 28 Bloch vectors. On the grid with 96 points it is 0.357%. A separate search for the band edges over the whole zone, on grids with 64, 80 and 96 points, gives a limit of 0.381% (`data/edges/silica_1.444_G1.jsonl`). The covering of the Brillouin zone shows for the plane-wave model that a frequency in the gap is not reached at any Bloch vector. Both the solid and the air are connected through the whole crystal, so that no channels are needed. The levels in the time domain, the transmission of slabs, the light beam and the tolerances were calculated for this crystal as well (`silica_1.444_G1` in `data/`). At the center of the gap a slab of 30 cells transmits at most 1.2&times;10<sup>-7</sup> of the light in any of the lateral Bloch vectors calculated.

`near_closing/` holds three crystals close to the index at which the gap closes, optimized further from the crystals with 208 bands below the gap:

| file in `crystals/near_closing/` | index | coefficients | gap, grid with 256 points | gap, limit |
|---|---|---|---|---|
| `index_1.3840.json` | 1.38399 | 23726 | 0.0063% | 0.008% |
| `index_1.3835.json` | 1.3835 | 23726 | 0.0040% | 0.007% |
| `index_1.3833.json` | 1.3833 | 11271 | 0.0014% | 0.004% |

These gaps open only on fine grids, first at 176, 192 and 224 points per edge in the order of the table. The widths are calculated at 20 to 24 Bloch vectors for each edge, selected in a search of the zone on coarser grids, and extrapolated from the four finest grids. For index 1.3835 the Brillouin zone was covered at a cut-off of 8 *k*<sub>n</sub> with 53,248 plane waves: a frequency in the gap is not reached by a mode of this plane-wave model at any Bloch vector (`bands/cover3.py`, 11,440 cubes, `data/covering_high_cutoff/index_1.3835.json`). At the 48 Bloch vectors the gap is open with plane waves from a cut-off of 6 *k*<sub>n</sub> on (`bands/pwfree.py`, `data/edges/index_1.3835_plane_waves.json`). For the other two crystals the covering was not calculated. All three contain closed air bubbles. The levels are in `data/edges/near_closing_fine_grids.json`.

`doubled_cells/` holds crystals whose primitive cell is two and four times as large as that of the crystals with 208 bands:

| file in `crystals/doubled_cells/` | index | bands below the gap | lattice | gap in frequency | plane waves of the covering | cubes |
|---|---|---|---|---|---|---|
| `silica_1.444_sc_416.json` | 1.4440 | 416 | simple cubic | 0.52% | 25,912 | 5,632 |
| `index_1.3410_sc_416.json` | 1.3410 | 416 | simple cubic | 0.013% | 25,912 | 5,632 |
| `index_1.3388_sc_416.json` | 1.3388 | 416 | simple cubic | 0.0054% | 25,912 | 1,264 |
| `silica_1.444_fcc_832.json` | 1.4440 | 832 | face-centered cubic | 0.52% | 26,565 | 688 |
| `index_1.3230_fcc_832.json` | 1.3230 | 832 | face-centered cubic | 0.0064% | 26,565 | 2,472 |

The widths are calculated with plane waves at Bloch vectors selected in a search of the zone, at the highest cut-off in `data/edges/doubled_cells_plane_waves.json` (7 to 9 *k*<sub>n</sub>). Results at higher cut-offs and on grids follow below. For all five crystals the Brillouin zone was covered: a frequency in the gap is not reached by a mode of the plane-wave model at any Bloch vector (`bands/cover3.py`, `data/covering_high_cutoff/`). The geometry of `index_1.3230_fcc_832.json` was optimized at the index 1.319.

The gaps of four of these crystals were also calculated on real-space grids of *M*<sup>3</sup> points per primitive cell (`bands/gridfree.py`), at 31 to 64 Bloch vectors close to the edges:

| file | gap on the finest grid | *M* | gap, limit |
|---|---|---|---|
| `silica_1.444_sc_416.json` | 0.524% | 200 | 0.526% |
| `index_1.3388_sc_416.json` | 0.0035% | 256 | 0.0060% |
| `silica_1.444_fcc_832.json` | 0.526% | 240 | 0.527% |
| `index_1.3230_fcc_832.json` | 0.0079% | 288 | 0.0093% |

With plane waves the width at the index 1.3388 is 0.0062% at a cut-off of 12 *k*<sub>n</sub>, and at 1.3230 it is 0.0085% at 10 *k*<sub>n</sub>. For the crystals of index 1.3388 and 1.3230 the whole zone was also searched on the grid, on a mesh of 24<sup>3</sup> Bloch vectors (2314 after reduction by symmetry). No level lies inside the gap. `python tables.py doubled` prints these numbers. The records are `doubled_cells_grids.json`, `doubled_cells_high_cutoffs.json` and `doubled_cells_zone_mesh.npz` in `data/edges/`.

The files in `doubled_cells/` list no `limiting_bloch_vectors`, so that `gap.py` does not run for them. The optimization started from crystals with half as many bands, whose coefficients were carried over to the larger cell (`bands/lift.py`).

A crystal is a level function on a cubic cell of edge *a*,

*L*(**r**) = *y*<sub>0</sub> + &Sigma;<sub>**h**</sub> [*c*<sub>**h**</sub> exp(2&pi;*i* **h**&middot;**r**/*a*) + c.c.],

with the dielectric where *L* > 0 and air elsewhere. The file gives `y0`, the integer vectors `hkl` and the real and imaginary parts `re` and `im` of the coefficients. `limiting_bloch_vectors` are the vectors of the highest level below and of the lowest level above the gap on the finest grid, in units of 2&pi;/*a*. The channels are round and connect the closed air bubbles with the open air. Their radius, centers and vectors are in units of *a*. `silica_1.444_11271_pairs_continued.json` lists six vectors close to the edges. The files `index_1.40_23726_pairs.json` and `index_1.4142_23726_pairs.json`, those in `more_bands/`, `other_band_numbers/` and `two_bands/` and `index_1.45.json`, `index_1.48.json`, `index_2.20.json` and `index_2.50.json` list none, so that `gap.py` does not run for them. `period_over_wavelength` in `other_band_numbers/`, `more_bands/` and `two_bands/` and in `index_1.45.json` and `index_1.48.json` comes from the search with plane waves and is approximate.

```bash
# properties of the crystal
python crystal.py crystals/silica_1.444_G1.json

# the solid on 128 x 128 x 128 points of the cubic cell, with the channels
python crystal.py crystals/silica_1.444.json --channels crystals/channels_silica_1.444.json --grid 128 silica.npz
```

For the 1.55 &mu;m wavelength the period is 4.81 &mu;m for `silica_1.444_G1.json` and 4.79 &mu;m for `silica_1.444.json`. The structure can be scaled to any other wavelength at which the material has the same index.

## Installation

Python 3.10 or newer is needed.

```bash
git clone https://github.com/hyoseokp/glass-photonic-band-gap.git
cd glass-photonic-band-gap
pip install -r requirements.txt
```

This is sufficient for `crystal.py`, `gap.py`, `tables.py`, `bound/` and `figures/`, which run on a CPU. The programs in `bands/` also need [PyTorch](https://pytorch.org), those in `time_domain/` need PyTorch and [TorchFDTD](https://github.com/hyoseokp/TorchFDTD) 1.8.0 (`pip install torchfdtd==1.8.0`). Full calculations with them need an NVIDIA GPU.

## Quick checks

```bash
# levels next to the gap at two Bloch vectors, with dense plane waves; seconds to a minute
python gap.py crystals/silica_1.444.json

# numbers of Tables S4 and S6 to S9 of the Supplemental Material and the gaps of the crystals with doubled cells, from the stored records
python tables.py

# estimate of the gap width from the overlap of the bands, c sqrt(D/pi) - D, against the calculated gaps
python figures/estimate.py

# Fig. 1 of the article, and the same figure for the crystal of version 1
python figures/fig1.py G1
python figures/fig1.py
```

`gap.py` prints 0.272% for silica with 1000 plane waves. This value is not converged, and two Bloch vectors do not show that a gap is complete. The search of the whole Brillouin zone, its covering with cubes and the extrapolation are described in the Supplemental Material. The records of these calculations are in `data/`.

[docs/REPRODUCE.md](docs/REPRODUCE.md) lists the scripts behind the figures and Tables S4 and S6 to S9 (of Table S8 the largest transmissions) and the commands of the full calculations.

## Contents

| path | content |
|---|---|
| [`crystals/`](crystals) | the crystals, and in `search_format/` the same crystals in the variables of the programs in `bands/` |
| [`crystal.py`](crystal.py), [`gap.py`](gap.py), [`tables.py`](tables.py) | reading a crystal, quick check of the gap, tables |
| [`data/`](data) | extrema of the bands on three grids, levels of the crystals with doubled cells on grids and with plane waves, covering of the zone, levels in the time domain, transmission of slabs, tolerances, data of the figures |
| [`figures/`](figures) | scripts of Figs. 1 to 4 and S1 to S4, and of figures of versions 1 and 2, which write PNG and PDF files here, and the estimate of the gap width (`estimate.py`) |
| [`search_history/`](search_history) | the runs from random coefficients to `silica_1.444.json`, stage by stage, with programs, start files, commands and records |
| [`tables_extra/`](tables_extra) | scripts of Tables S1 (with the silica crystal of version 1), S2 and S5, and of Tables S9 and S10 of version 1 |
| [`independent/`](independent) | a separate plane-wave program used to check the gaps |
| [`bands/`](bands) | search for crystals, band programs, covering of the zone, tolerances |
| [`time_domain/`](time_domain) | levels, slabs, a light beam on a slab and emission of a dipole with TorchFDTD |
| [`bound/`](bound) | curves of the upper bound on the width, exactly solvable scalar structures |
| [`lean/`](lean) | Lean 4 proof of the upper bound on the width, with a list of what is proved and what is assumed |

The programs in `bands/` and `time_domain/` are the research programs in the form in which they were used. They are compact and only briefly commented.

The archive on Zenodo (DOI 10.5281/zenodo.25601298, which leads to the latest version) contains the same files and in addition the recorded signals and fluxes of the time-domain calculations. For questions, please open an issue.

## Citation

If you use the crystals, the code or the data, please cite the article and the archive ([CITATION.cff](CITATION.cff)).

```bibtex
@misc{park2026glass,
  author        = {Park, Hyoseok and Park, Yeonsang},
  title         = {Complete photonic band gap in silica glass},
  year          = {2026},
  eprint        = {2612.41370},
  archivePrefix = {arXiv}
}

@misc{park2026glassarchive,
  author    = {Park, Hyoseok},
  title     = {Complete photonic band gap in silica glass: crystals, code and data},
  publisher = {Zenodo},
  version   = {1.7.1},
  year      = {2026},
  doi       = {10.5281/zenodo.25601298}
}
```

## Licenses

The code is under the [MIT License](LICENSE), the crystals and the data are under [CC BY 4.0](LICENSE-DATA.md). The pictures in `docs/images/` (parts of Figs. 1 and 4 of the article) are covered by neither license.
