# Search history of the silica crystal (refractive index 1.444, bcc, N=208)

This is the chain of runs that led from random coefficients to `crystals/silica_1.444.json` (3349 pairs, gap 0.31%), called the published crystal below. The later continuation to `crystals/silica_1.444_G1.json` is not in this folder. For each stage, one folder holds the programs as they were at the time, the start file, the full records, the log and the run command.

## Table of stages

Widths are frequency widths (%), evaluated at the plane-wave cutoff used in the search. They differ from the grid-limit values (0.23 % for 479 pairs is in the text of the Supplemental Material, and 0.31 % for 3349 pairs is in its grid table).
The `g` in the records is the energy width, and the frequency width is about `g/2`.

| Stage | Folder | Refractive index | Width, first line → line used | Coefficient pairs | Line that starts the next stage | GPU time (1 GPU) |
|---|---|---|---|---|---|---|
| 1 | `stage1_scalar_start` | 1.732 → 1.405 | -0.869 → -0.318 | 479 | `R208_0.jsonl` line 27 | Limit 168 min; the job was stopped after about 62 min. The scalar-wave part took 807 s (25 starting points) |
| 2 | `stage2_normal_rule` | 1.412 → 1.4205 | -0.398 → +0.147 | 479 | `R208_0.jsonl` line 95 | 168.6 min |
| 3 (first run) | `stage3_index_1.45` | 1.45 | +0.091 → +0.284 | 479 | `F208_145a.jsonl` line 14 | Limit 45 min |
| 3 (second run) | `stage3_index_1.45` | 1.45 | +0.284 → +0.285 | 479 | `F208_145f.jsonl` line 11 | Limit 125 min; the two runs took 172.1 min in total |
| 4 | `stage4_silica_479_pairs` | 1.444 | +0.156 → +0.249 | 479 | `H1444.jsonl` line 5 | Limit 148 min; converged at 1534 s and then stopped |
| 5 | `stage5_1731_pairs` | 1.444 | +0.134 → +0.333 | 1731 | `K1444a.jsonl` line 14 | Limit 22 min |
| 6 | `stage6_3349_pairs` | 1.444 | +0.230 → +0.358 | 3349 | `P1444.jsonl` line 10 = published crystal | Limit 70 min; the line used was saved at 2929 s |

- The width drops at the first line of stages 4, 5 and 6 because the same coefficients are evaluated at a different refractive index or a different cutoff (stage 4: 2.0 → 2.6, stage 5: 2.6 → 2.0, stage 6: 2.0 → 2.6).
- Within a stage, neighboring lines are successive saves of the same run. A tag ending in b, c, … marks a restart from a random perturbation of the best crystal found up to that point.
- The original calculations ran on an NVIDIA GH200 with Python 3.12 and PyTorch 2.7.

## Contents of the folders

- `*.py`, `fine.sh`: these are the exact versions sent to that run, without modification. The versions of `seq.py`, `ho.py` and `ex.py` differ between stages, and `ho.py` differs from the version in `bands/` at every stage. Do not mix them.
- `remap.py` of stage 5: a first version transferred only 1695 coefficient pairs and was not used further. The corrected version, which gives the 1731 pairs of the log, is included here. The output of this version matches the content of the saved `s_K1444a.jsonl`.
- `start/`: these are start files that keep only the line the program originally selected. Stage 3 has one line from each of three original files (`light14_R208_0` was selected after the three files were compared). The other two files are side branches outside the lineage.
- `records/`: these are the full records of the original runs. `s_*.jsonl` is the starting crystal immediately after the number of coefficient pairs was increased.
- `log.txt`: this is the original log. Library warnings, blank lines and server paths were removed. No numbers were changed.
- `run.sh`: this contains the original command (as a comment) and the command rewritten with relative paths. Results are saved in `out/`, and `records/` is left unchanged.

## Running

Run the commands in the folder `search_history/`.

```bash
bash stage6_3349_pairs/run.sh                 # GPU, original time limit
MINUTES=10 bash stage6_3349_pairs/run.sh      # different time limit (minutes)
bash stage3_index_1.45/run.sh f               # second run of stage 3 only
DEV=cpu MEM=2e9 NT=2 MINUTES=.01 timeout 60 bash stage6_3349_pairs/run.sh   # start test on a CPU
python check.py                               # links between stages, a few seconds
python check.py gap                           # recalculation of the saved widths on a CPU, about 4 minutes
python check.py gap 4 -n 8                    # one stage only, 8 k points
```

`run.sh` calls `python3`, which must be a Python with PyTorch installed. `MEM` is the memory used per batch (bytes); its original value from stage 3 onward is 1.6e10 (in stages 1 and 2 it is set automatically from the GPU memory). `NT` is the number of CPU threads.

## What can and cannot be repeated

- **No record was saved of the crystal immediately after the scalar-wave optimization.** The first line of the stage 1 record is the first save after the switch to Maxwell's equations at refractive index 1.732. By the sorting rule of the log (in descending order of the final width), it descends from starting point 5. This link has not been confirmed from the coefficients.
- Stage 1 starts from random seed 0, but the end of its scalar-wave part is set by time (it ended at 25 of 60). A different GPU, a different PyTorch version or a different speed may lead to a different path. Reproduction of the same crystal is not guaranteed.
- From stage 2 onward, the steps may also differ on other devices because of the single-precision arithmetic and the time limit. An exact continuation is guaranteed only for the start from the saved files in `start/`.
- The start file of stage 4, `h1.jsonl`, is line 11 of the second run of stage 3 with only the square of the refractive index changed from 2.1025 to 2.0851 (coefficient difference 0). The number 10 at the end of the `src` entry in the file is counted from 0. The script that made this file was not found.
- Among the original commands, stage 5 continued with a second calculation at cutoff 2.6 from the same line (K1444), and stages 4 and 6 continued with a check over the full zone (`verify2.py`). These are outside the lineage of the published crystal and are therefore left out of `run.sh`.
- `TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0`: the original jobs set this from stage 4 onward. It was not set in the job files of stages 1–3, so it is not added there. According to a comment in the job file, the default value in the original container is 1. The programs of all stages set `allow_tf32=False` themselves.

## Results of the checks

- `check.py`: all items pass. At the six places where the file changes, the coefficient overlap is 1.00000000 and the largest coefficient difference is 0. In 479 → 1731 → 3349 pairs, the new coefficients start at 0. The difference between line 10 of stage 6 and `crystals/search_format/silica_1.444.jsonl` is 0.
- Applying the selection rule of the programs to the full records gives the same lines (stage 1: 27, stage 2: 95, stage 3: 14, stage 4: 5, stage 5: 14).
- The coefficient overlap with the published crystal is 0.415 for the first line of stage 1, 0.641 for the first line of stage 2, 0.945 for the first line of stage 3, 0.955 for the first line of stage 5 and 0.988 for the first line of stage 6.
- `check.py gap`: this recalculates only the 4 k points closest to the band edges. It is not a check over the full zone.

| Stage | First line, saved / recalculated (%) | Line used, saved / recalculated (%) |
|---|---|---|
| 1 | -0.8691 / -0.8687 | -0.3178 / -0.3178 |
| 2 | -0.3977 / -0.3977 | +0.1467 / +0.1467 |
| 3 (first run) | +0.0908 / +0.0908 | +0.2838 / +0.2839 |
| 3 (second run) | +0.2839 / +0.2839 | +0.2850 / +0.2850 |
| 4 | +0.1565 / +0.1565 | +0.2487 / +0.2488 |
| 5 | +0.1343 / +0.1342 | +0.3332 / +0.3332 |
| 6 | +0.2302 / +0.2302 | +0.3583 / +0.3584 |

- Start test on a CPU (2 threads, 60–100 s, PyTorch 2.10): `run.sh` for stages 3 (both runs), 4, 5 and 6 and for refractive indices 1.52 and 1.40 printed the same start line as the original log. Example: `start bcc208_R_ex_s0a index 1.4440 stored gap +0.666 %`. The `s_*.jsonl` files of stages 5 and 6 and of the two crystals have the same content as the original files.
- Stage 2 reached the header line (`waves 832 kept 192 parameters 959`) within 81 s. This program does not print the start line it selected; the selected line is confirmed with `check.py`.
- **The start of stage 1 cannot be confirmed on a CPU in about a minute.** With 1 starting point (`NS=1`), there was no output for 100 s, and no error.
- No stage was rerun on a GPU. No test completed a full optimization step.

## Other published crystals (`other_crystals/`)

Only the last optimization is included. The earlier runs are not included.

| Refractive index | N, pairs | Start file | Published crystal | Search width % |
|---|---|---|---|---|
| 1.52 | 136, 2160 | `K152.jsonl` (1121 pairs, line 10 of the original record) | `P152.jsonl` line 8, difference 0 | 0.918 |
| 1.40 | 208, 1731 | `H1414_0_g1.6.jsonl` (refractive index 1.4142, 1731 pairs, line 12 of the original record) | `K1400b.jsonl` line 4, difference 0 | 0.070 |
| 1.4142 | 208, 479 | None | `H1414.jsonl` line 3, difference 0 | 0.093 |

- 1.52 and 1.40 include a `run.sh`. They use the programs in `stage6_3349_pairs` and `stage5_1731_pairs`, respectively, and the results are also saved in `out/` of those folders.
- **The command and log for 1.4142 were not found.** Only the record is included. The coefficients of its first line have difference 0 from line 5 of the record of the crystal at refractive index 1.42 (that crystal started from `stage4_silica_479_pairs` and is not included in this folder).
- Crystals with refractive index 1.60 and above and crystals with other band numbers are not included in this folder.
