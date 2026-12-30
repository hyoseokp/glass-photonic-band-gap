"""python3 lift.py IN.jsonl OUT.jsonl GM : best design of IN (lowest expected index) with the shape coefficients up to GM x 2 k_n, new ones zero; fills a new file"""
import os,sys,json
av=sys.argv[:];sys.argv=['x'];os.environ.setdefault('PW','.75,1.25')
from ex import *
f,o,gm=av[1],av[2],float(av[3]);dev=os.environ.get('DEV','cuda');L=[json.loads(x) for x in open(f) if x.endswith(']}\n')];L=[l for l in L if l['g']>float(os.environ.get('GMIN','.0002'))];l=min(L,key=lambda v:v['R']-v['g']/.06)
mk=lambda g:seq.FF(l['lat'],l['n'],'P1',pw=(.75,1.25),cq=1.,gm=g,dev=dev)
A,B=mk(float(l['gm'])),mk(gm);D={}
for j,v in enumerate(B.G):D[tuple(int(a) for a in v)]=(j,1);D[tuple(-int(a) for a in v)]=(j,-1)
y=np.array(l['y'],float);z=np.zeros(B.np);z[0]=y[0];assert len(y)==A.np
for q,v in enumerate(A.G):j,s=D[tuple(int(a) for a in v)];z[1+j]=y[1+q];z[1+B.P+j]=s*y[1+A.P+q]
S=Sym(B,'R');w=S.proj(z[1:]);print('threefold error',float(np.abs(w/np.linalg.norm(w)-z[1:]/np.linalg.norm(z[1:])).max()),'parameters',A.np,'->',B.np);z[1:]=w
l.update(y=z.tolist(),gm=gm,g=float(l['g']),tag=l['tag']+f'_gm{gm:g}');open(o,'w').write(json.dumps(l)+'\n');print('index',l['R']**.5,'stored gap',100*l['g'],flush=True)
