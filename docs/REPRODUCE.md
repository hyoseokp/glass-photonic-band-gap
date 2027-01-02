# Figures, tables and calculations

Run the commands from the root of the repository unless a folder is given. The numbers of figures are those of version 3 of the article. The numbers of Tables S1 to S9 are the same in versions 2 and 3. Results that only earlier versions contain are marked. Some scripts contain changes made after version 3: Figs. 1(e) and 3(a) use the crystals `index_1.40_23726_pairs` and `index_1.4142_23726_pairs` and fits that are linear in the index, Fig. 1(e) shows 136 and 208 bands only, and Figs. S3 and S4 have an additional line through the Bloch vectors of the band edges.

## From the stored records (CPU, seconds)

| result | command | records |
|---|---|---|
| Fig. 1 of version 1 | `python figures/fig1.py` | `data/figures/bands_silica_1.444.npz`, `data/figures/cell_silica.png` |
| Fig. 1(a), (b) | `python figures/fig1.py G1` | `data/figures/bands_silica_1.444_G1.npz`, `data/figures/cell_silica_G1.png` |
| Fig. 1(c) to (e) | `python figures/fig2.py` | `data/figures/bragg_directions.npz`, `data/figures/figure2.json`, widths in the script and in `figures/fit_widths.py` |
| Eq. (2), estimated widths and closing indices | `python figures/estimate.py` | `crystals/`, `data/figures/figure2.json` |
| Fig. 2 | `python figures/fig_design.py` | `search_history/`, `data/figures/bands_silica_1.444.npz`, `data/figures/edge_fields_silica_1.444.npz` |
| Fig. S1 | `python figures/figs1.py` | `data/figures/fourier_components.npz` |
| Fig. S2 | `python figures/figs2.py` | `data/figures/bands_index_1.52.npz`, `data/figures/cell_index_1.52.png`, `data/slabs/index_1.52.json` |
| Fig. S3 of version 2 | `python figures/figs3.py` | `data/figures/bands_index_1.40.npz`, `data/figures/cell_index_1.40.png` |
| Fig. S4 of version 2 | `python figures/figs4.py` | `data/figures/bands_index_1.3835.npz`, `data/figures/cell_index_1.3835.png` |
| Fig. 3 of version 1 | `python figures/fig3.py` | `data/slabs/silica_1.444.json`, `data/figures/beam_silica.npz` |
| Fig. 4 | `python figures/fig3.py G1` | `data/slabs/silica_1.444_G1.json`, `data/figures/beam_silica_G1.npz` |
| Fig. 4 of version 1 | `python figures/fig4.py` | `data/figures/bound_curve.txt`, `contrast.json` |
| Fig. 3, crystals with doubled cells | `python figures/fig_doubled.py`; fits: `python figures/fit_widths.py` | widths in the scripts, from `data/edges/doubled_cells_plane_waves.json` and `reoptimized_208_plane_waves.json` |
| Figs. S3 and S4, bands and density of states of the crystals of index 1.339 and 1.323 | `python figures/fig_lowest.py 416`, `python figures/fig_lowest.py 832` | `data/figures/bands_doubled_cells.npz`: levels (omega/(c0 kn))^2 next to the gap, half of them below it, along the path (`path_*`) and on the mesh (`mesh_*`), for 416 and 832 bands; Bloch vectors `*_k_*`, position on the path `path_x_*`, weights `mesh_weight_*`; `edge_path_*`: line through the Bloch vectors of the two edges |
| Gaps of the crystals with doubled cells on grids and with plane waves at high cut-offs, search of the whole zone on the grid | `python tables.py doubled` | `data/edges/doubled_cells_*` |
| Table S4, gaps | `python tables.py gaps` | `data/edges/` |
| Table S6, levels in the time domain | `python tables.py time` | `data/time_domain/` |
| Table S7, covering of the zone | `python tables.py covering` | `data/covering/` |
| Table S8, slabs (largest transmission) | `python tables.py slabs` | `data/slabs/` |
| Table S9, tolerances | `python tables.py tolerance` | `data/tolerance/` |

`silica_1.444_G1` is the silica crystal of version 2, `silica_1.444` that of version 1. `tables.py` prints both. `data/edges/silica_1.444_G1_fine_grids.json` holds its levels at 28 Bloch vectors on grids with up to 176 points per edge.

The figures are written to `figures/`. The font is Arial (the article uses Times New Roman). Without it matplotlib takes another one and the figures look slightly different.

The last four rows of Table S3 of version 1 are the records `data/edges/silica_1.444_*_pairs.jsonl`. `tables.py gaps` also prints the crystal of index 2.20 on the grids with 64 and 80 points. Its upper extremum moves from grid to grid, so that the outermost levels are extrapolated there. Close to the point H the signals do not resolve all levels. For the upper edges of the silica crystals in Table S6 the number of the band is therefore that of the grid program.

These data are made by

- `python figures/bragg_directions.py` (directions of the Bragg planes in Fig. 1(c)),
- `python figures/edge_fields.py` (fields of the two modes at the edges of the gap in Fig. 2, plane waves on a CPU),
- `python bound/bound_curve.py` and `python bound/exact_structures.py` (the first writes the curve of Fig. 4 of version 1),
- `python figures/render_cell.py crystals/silica_1.444.json OUT.png 2800` (picture of the cell; the stored one was drawn with one ray per pixel, `SS=1`, before the change of color in `fig1.py`).

Further tables, run from the root of the package:

- `python tables_extra/geometry/table_s1.py` and `python tables_extra/geometry/table_s2.py` (Tables S1 and S2; the silica columns of `table_s1.py` are those of version 1, `silica_1.444` without and with channels),
- `python tables_extra/separate_check/table_s4.py` (Table S5),
- `python tables_extra/bound/table_s9.py` and `python tables_extra/bound/table_s10.py` (Tables S9 and S10 of version 1).

`python tables_extra/geometry/silica.py` gives the geometry of the silica crystals with 208 and 416 bands (Sec. "Tolerances" of the Supplemental Material).

`table_s1.py` takes 1 to 2.5 minutes per column (about 30 s with `--quick`, without the lengths and thin parts), `table_s2.py` about 30 s.

`search_history/` holds the runs that led to the silica crystal, stage by stage, with programs, start files, commands and records.

## Full calculations

These lines are run in the folder `bands/`. They show the arguments and environment variables of the final runs. Most take minutes to an hour on one GPU with 96 GB (NVIDIA GH200). `MEM` is the memory in bytes that a batch may use. `python` and `python3`, which the shell scripts call, have to be a version with PyTorch. `S` stands for `../crystals/search_format`.

Search, starting from an earlier crystal of the same lattice and number of bands (index 1.52; the arguments are input, output name, lattice, bands, permittivity, minutes):

```bash
mkdir -p out
GM=2.0 MEM=1.6e10 CQ=2.6 NA=1500 D0=.02 bash fine.sh START.jsonl P152 bcc 136 2.3104 35
```

`sstart.py` makes random starts and `seq.py` and `ex.py` optimize them.

Whole-zone search with plane waves, then all separate extrema on the grids, then the extrema followed on each grid (silica):

```bash
S=../crystals/search_format
GM=2.0 MEM=1.6e10 PW=.7,1.3 python verify2.py $S/silica_1.444.jsonl fX out/v.jsonl 2.6,3.0 8,12,14 1000 64,80,96
GM=2.0 MEM=1.6e10 PW=.7,1.3 MA=128 python zone.py $S/silica_1.444.jsonl fX out/z.jsonl 2.6 8,12,14 1500 .001 64,80
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 NT=60 python climb.py $S/silica_1.444.jsonl fX out/z.jsonl out/c.jsonl 64,80,96 .0005
```

`data/edges/` holds the output of `climb.py`. For a crystal with channels put `CHAN=$S/channels_silica_1.444.json` in front of the command.

Covering of the Brillouin zone at a cut-off of 2.6 *k*<sub>n</sub> (48 processes with 4 threads; the energy that is excluded is found on a GPU first):

```bash
bash covering.sh $S/silica_1.444.jsonl fX 2.6 C1444 48 4
```

Covering for the crystal of index 1.3835 at a cut-off of 8 *k*<sub>n</sub>, on GPUs (part *i* of 68, about 25 minutes each on a GH200 GPU; all parts together cover the zone):

```
cd bands; S=../crystals/search_format
MC=8 KP=1.45 PART=$i/68 python cover3.py $S/index_1.3835.jsonl 0 8 0.73805665 p$i.json
```

`cover3.py` eliminates the outer plane waves on 204 cubes with side (2&pi;/*a*)/8 and tests the reduced matrix on cubes with side (2&pi;/*a*)/32 or smaller. `pwfree.py` gives the levels at single Bloch vectors with up to 285,000 plane waves.

Coverings for the crystals with doubled cells (one part per coarse cube; 88 parts for the simple cubic and 86 for the face-centered cubic lattice; `OFF=1` keeps the large matrices in the memory of the host):

```
MC=8 KP=1.45 PART=$i/88 python cover3.py $S/index_1.3388_sc_416.jsonl 0 5 0.7582655 p$i.json
MC=5 MF=10 KP=1.3 OFF=1 PART=$i/86 python cover3.py $S/index_1.3230_fcc_832.jsonl 0 4 0.7648100 p$i.json
```

The values of E0 and the cut-offs of the other crystals are in `data/covering_high_cutoff/`.

Levels next to the gap of these crystals on real-space grids (`KS.npy` holds the Bloch vectors in primitive coordinates; the last argument is the cut-off of the first solution). With *M* = 288 the program needs 67 GB of GPU memory and about 20 s per Bloch vector on a GH200 GPU:

```
export NT=3 KB=4 TOL=3e-5 IT=40 HC=5.5 BI=4 WMAX=42 BS=2
python gridfree.py $S/index_1.3230_fcc_832.jsonl 0 KS.npy $i/128 g$i.jsonl 192,216,256,288 2.6
python gridfree.py $S/index_1.3388_sc_416.jsonl 0 KS.npy $i/128 g$i.jsonl 160,192,224,256 2.6
```

For the mesh of the whole zone only the grids 288 and 256 were used, with the Bloch vectors `k` of `data/edges/doubled_cells_zone_mesh.npz`. The plane waves on this mesh have the cut-offs of the covering, 4 *k*<sub>n</sub> for 832 and 5 *k*<sub>n</sub> for 416 bands (`pwfree.py`; the last argument is again the cut-off of the first solution):

```
python pwfree.py $S/index_1.3230_fcc_832.jsonl 0 4 " K1;K2" 2.0
python pwfree.py $S/index_1.3388_sc_416.jsonl 0 5 " K1;K2" 2.5
```

The covering refers to the discretized problem with a fixed set of plane waves and in floating-point arithmetic. It is meant to exclude that a Bloch vector was missed there. It is not a proof for Maxwell's equations in the continuum.

Tolerances (silica; the crystal, cut-off, output, kind of deviation and amplitudes):

```bash
ME=96 MEM=1.6e10 python toler.py $S/silica_1.444.jsonl 2.3 out/strain.jsonl strain:001 0,.3,.6,.9,1.2
ME=96 MEM=1.6e10 python toler.py $S/silica_1.444.jsonl 2.3 out/rough.jsonl rough:1:p .15,.3,.45,.6,.75,.9
ME=96 MEM=1.6e10 python toler.py $S/silica_1.444.jsonl 2.3 out/voxel.jsonl voxel:001:2 1,2,3,4
```

Bands and density of states of Figs. 1 and S2, and of Fig. S3 of version 2:

```bash
MEM=1.6e10 python figs.py $S/silica_1.444.jsonl fX out/fig.npz 2.3
```

The bands of Fig. S4 of version 2 were calculated with `path.py` along the lines in the zone at a cut-off of 10 *k*<sub>n</sub> and on a mesh for the density of states at 7 *k*<sub>n</sub>, on 64 GPUs. The Bloch vectors are in `data/figures/bands_index_1.3835.npz` (`k_path` and `k_mesh`, in primitive coordinates) and are given to the program as a file `KS.npy`:

```bash
python path.py $S/index_1.3835.jsonl 0 10 KS.npy $i/64 out/p$i.npz
```

The time-domain calculations are run in the folder `time_domain/`:

```bash
mkdir -p out
T=../data/time_domain/silica_1.444
for N in 72 112 144; do python fdtd_bands.py $T/setup.json out 0,1 $N 0,1 688; done
python gapfit.py $T/setup.json $T/ref.json out/N*.jsonl     # see the note below

# slabs of 10, 20 and 30 cells and the reference without a slab
mkdir -p out_slab
cp ../data/slabs/edges_grid_silica_1.444.json out_slab/edges_grid.json     # band edges on the grid of the slabs
for N in 48 56 64; do for L in 0 10 20 30; do python slab.py ../data/slabs/setup_silica_1.444.json out_slab/s_${N}_5_L$L.npz $N 5,5 $L 3000 0; done; done
python slabfit.py ../data/slabs/setup_silica_1.444.json out_slab

# light beam on a slab of 16 cells, Fig. 4(b) and (c); writes the fields at 16 frequencies.
# data/figures/beam_silica.npz holds the intensity at two of them, shifted sideways so that the beam meets the slab in the middle
python beam.py ../data/slabs/setup_silica_1.444.json out/beam.npz 64 14 16 3000 35 3.5 14

# dipole in a cube of 9 cells of the crystal of index 1.52, and in air
python emit.py ../data/slabs/setup_index_1.52.json out/e_0.npz 32 0 400 1
python emit.py ../data/slabs/setup_index_1.52.json out/e_9.npz 32 9 1600 1
python emitfit.py out/e_9.npz out/e_0.npz
```

`gapfit.py` stops for the silica crystals with the message that the band numbers are not unique, because levels close to H are not resolved. `python tables.py time` fits the same records in a narrower window.

For the crystal of index 1.52 the slabs were calculated with 32 grid cells per period and 2000 periods. `fdtd_bands_ch.py` with `CHAN=channels_silica_1.444.json` takes the channels into account.

The records of the crystal `silica_1.444_G1` were made with the same commands and `silica_1.444_G1` in place of `silica_1.444` (two Bloch vectors, `0` and `1`, for the levels).

## Separate check

`independent/planewaves.py` is one of the two programs of Table S5. `gap.py` uses it. The second one, an iterative solver on a grid, is `tables_extra/separate_check/fc_it.py`.
