#!/bin/bash
# Stage 2: plane waves with the rule for the normal field component, index still free
# Original command (paths made relative, minutes as given on the cluster):
#   FF=1 SG=R AIM=.003 NA=700 NB=7 NS=2 PART=.2 PW=.7,1.3 python3 seq.py out/R208_0.jsonl 168 bcc 208 P1 0 "file:(stage 1)/R208*.jsonl:-.01" 2.2
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export FF=1 SG=R AIM=.003 NA=700 NB=7 NS=2 PART=.2 PW=.7,1.3
python3 seq.py out/R208_0.jsonl ${MINUTES:-168} bcc 208 P1 0 "file:start/R208*.jsonl:-.01" 2.2
