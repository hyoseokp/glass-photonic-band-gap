"""Reader for the raw files of the plane-wave program (one json object per line) and of the grid program (objects separated by a literal backslash-n)."""
import json
D=json.JSONDecoder()
def read(f):
    s=open(f,encoding='utf-8').read();o=[];i=0
    while True:
        i=s.find('{',i)
        if i<0:return o
        try:v,i=D.raw_decode(s,i);o.append(v)
        except ValueError:i+=1
