#!/bin/bash
# fine.sh IN OUT LAT N RATIO MINUTES   largest gap at a fixed ratio from the widest design of the file IN, carried over to the Fourier range GM and the stretch SHEAR; result out/OUT.jsonl
export SHEAR=${SHEAR:-0} FF=1 SG=R NB=5 NK=12,16 SEP=.012 UP=9999 FIX=1 RTOL=9 AIM=.004 PW=.7,1.3 MEM=${MEM:-1.6e10}
python3 remap.py $1 fX out/s_$2.jsonl && python3 ex.py out/$2.jsonl $6 $3 $4 P1 0 "file:out/s_$2.jsonl:-1" $5
