# Complete photonic band gap in silica glass

[![arXiv](https://img.shields.io/badge/arXiv-2612.41370-b31b1b.svg)](https://arxiv.org/abs/2612.41370)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25601298.svg)](https://doi.org/10.5281/zenodo.25601298)

Crystals, code and data for the article of this title by Hyoseok Park, Department of Physics, Chungnam National University, Daejeon, Republic of Korea ([arXiv:2612.41370](https://arxiv.org/abs/2612.41370)).

In a complete photonic band gap light cannot propagate in any direction, whatever its polarization. The lower the refractive index of the material, the harder it is to open such a gap. This repository holds crystals of silica (index 1.444 at a wavelength of 1.55 &mu;m) and air for which we calculate a complete gap of 0.31% in frequency, and crystals with gaps at other indices between 1.40 and 2.5. The lowest index for which a complete gap had been calculated before is 1.547 ([A. Itin, arXiv:2611.32789](https://arxiv.org/abs/2611.32789)).

All results for the crystals are numerical. No crystal has been made, and absorption is neglected in the calculations of bands and slabs.

The article also derives an upper bound on the gap width at weak contrast. The core of this proof, for scalar waves and for light, is formalized in Lean 4 and compiles without `sorry`. [`lean/`](lean) contains the proof and lists what is proved and what is assumed.

<p align="center"><img src="docs/images/silica_cell.png" width="380" alt="One cubic cell of the silica crystal"></p>

One cubic cell of the silica crystal. *a* is the period, &lambda; the vacuum wavelength at midgap.

![Levels near the gap and density of states for silica](docs/images/band_gaps.png)

Levels near the gap along lines in the Brillouin zone, and the density of states (DOS) divided by that of a homogeneous medium with equally many states below the gap, for silica. The complete gap is shaded. The levels shown, calculated with plane waves, are about 0.5% too high in frequency.

![Light beam on a slab of the silica crystal below the gap and at the gap](docs/images/beam.png)

Intensity of a light beam that falls from the upper left on a slab of 16 cells of the silica crystal (between the dashed lines), at a frequency 1.7% below the center of the complete gap (top) and at its center (bottom), calculated with TorchFDTD.

## The crystals

| file in [`crystals/`](crystals) | index | bands below the gap | gap in frequency | period *a*/&lambda; |
|---|---|---|---|---|
| `silica_1.444.json` | 1.444 | 208 | 0.310% | 3.09 |
| the same with `channels_silica_1.444.json` | 1.444 | 208 | 0.291% | 3.09 |
| `index_1.52.json` | 1.52 | 136 | 0.836% | 2.62 |
| `index_1.4142.json` | 1.4142 | 208 | 0.091% | 3.12 |
| `index_1.40.json` | 1.40 | 208 | 0.049% | 3.13 |
| the same with `channels_index_1.40.json` | 1.40 | 208 | 0.044% | 3.13 |
| `index_1.60.json` | 1.60 | 136 | 1.50% | 2.54 |
| `index_1.70.json` | 1.70 | 136 | 2.21% | 2.46 |
| `index_2.00.json` | 2.00 | 136 | 4.80% | 2.26 |

The widths are limits for an infinitely fine grid. The lattice of these crystals is body-centered cubic. The gaps of `index_2.20.json` and `index_2.50.json` (about 6.6% and 8.8%) were calculated at fixed Bloch vectors and are not final. `other_band_numbers/` holds the best crystals found with other lattices and numbers of bands (Fig. 2(b) of the article). The index in these files is close to the one at which the gap closes, and the gaps are narrow; for `fcc_12` and `fcc_30` the extrapolated width is slightly negative, −0.04% and −0.03%. `two_bands/` holds the diamond-like crystals with two bands below the gap (Fig. 2(c)). `more_coefficients/` holds four silica crystals for which the optimization was continued with 3349, 6443, 11271 and 17764 coefficients. Their gaps are 0.310%, 0.306%, 0.298% and 0.293%.

A crystal is a level function on a cubic cell of edge *a*,

*L*(**r**) = *y*<sub>0</sub> + &Sigma;<sub>**h**</sub> [*c*<sub>**h**</sub> exp(2&pi;*i* **h**&middot;**r**/*a*) + c.c.],

with the dielectric where *L* > 0 and air elsewhere. The file gives `y0`, the integer vectors `hkl` and the real and imaginary parts `re` and `im` of the coefficients. `limiting_bloch_vectors` are the vectors of the highest level below and of the lowest level above the gap on the finest grid, in units of 2&pi;/*a*. The channels are round and connect the closed air bubbles with the open air. Their radius, centers and vectors are in units of *a*. `period_over_wavelength` in `other_band_numbers/` and `two_bands/` comes from the search with plane waves and is approximate.

```bash
# properties of the crystal
python crystal.py crystals/silica_1.444.json

# the solid on 128 x 128 x 128 points of the cubic cell, with the channels
python crystal.py crystals/silica_1.444.json --channels crystals/channels_silica_1.444.json --grid 128 silica.npz
```

For the 1.55 &mu;m wavelength the period of the silica crystal is 4.79 &mu;m. The structure can be scaled to any other wavelength at which the material has the same index.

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

# numbers of Tables S3 and S5 to S8 of the Supplemental Material from the stored records
python tables.py

# Figs. 1 to 4 of the article
python figures/fig1.py
```

`gap.py` prints 0.272% for silica with 1000 plane waves. This value is not converged, and two Bloch vectors do not show that a gap is complete. The search of the whole Brillouin zone, its covering with cubes and the extrapolation are described in the Supplemental Material. The records of these calculations are in `data/`.

[docs/REPRODUCE.md](docs/REPRODUCE.md) lists the scripts behind the figures and Tables S3 and S5 to S8 (of Table S7 the largest transmissions) and the commands of the full calculations.

## Contents

| path | content |
|---|---|
| [`crystals/`](crystals) | the crystals, and in `search_format/` the same crystals in the variables of the programs in `bands/` |
| [`crystal.py`](crystal.py), [`gap.py`](gap.py), [`tables.py`](tables.py) | reading a crystal, quick check of the gap, tables |
| [`data/`](data) | extrema of the bands on three grids, covering of the zone, levels in the time domain, transmission of slabs, tolerances, data of the figures |
| [`figures/`](figures) | scripts of Figs. 1 to 4 and S1 to S3, which write PNG and PDF files here |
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
  author        = {Park, Hyoseok},
  title         = {Complete photonic band gap in silica glass},
  year          = {2026},
  eprint        = {2612.41370},
  archivePrefix = {arXiv}
}

@misc{park2026glassarchive,
  author    = {Park, Hyoseok},
  title     = {Complete photonic band gap in silica glass: crystals, code and data},
  publisher = {Zenodo},
  version   = {1.3.0},
  year      = {2026},
  doi       = {10.5281/zenodo.25601298}
}
```

## Licenses

The code is under the [MIT License](LICENSE), the crystals and the data are under [CC BY 4.0](LICENSE-DATA.md). The pictures in `docs/images/` are parts of Figs. 1 and 3 of the article and are covered by neither license.
