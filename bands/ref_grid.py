"""Reference levels at the k-points of a design from the FFT-grid program (mp.py): 30 bands on each side of the gap on two grids and the limit for a fine grid (error ~ 1/M^2). Same method as MPB, so it knows nothing about the time signals.
python ref_grid.py DESIGN.json VER.json OUT.json 64,80 [K,K,..] [cpu]     VER.json: the design in the variables of ho.py"""
import json,sys,time
from mp import *
torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False
D,V,O,Ms=sys.argv[1:5];d=json.load(open(D));l=json.load(open(V));y=np.array(l['y']);n=d['n'];K=[int(v) for v in sys.argv[5].split(',')] if len(sys.argv)>5 else range(len(d['k']));dev=sys.argv[6] if len(sys.argv)>6 else 'cuda';C=Crystal(l['lat'],n,l['mode'],cq=2.3,gm=l.get('gm',1.06),dev=dev,single=False);out={q:{} for q in K};c=min(30,n-1);a,b=n-c,n+c
for M in [int(v) for v in Ms.split(',')]:
    G=Grid(C,y,l['R'],M);G.eh=C.eh(y,l['R'])
    for q in K:t=time.time();G.setk(d['k_prim'][q]);w,r,i=G.lob(G.start(d['k_prim'][q],l['R'],b+16),b-1);out[q][M]=w[a:b];print(f'grid {M} k-point {q}: E {n}: {w[n-1]:.5f}, {n+1}: {w[n]:.5f}, residual {r:.1e}, {i} iterations, {time.time()-t:.0f} s',flush=True)
    del G
R=[]
for q in K:
    M=sorted(out[q]);u=out[q][M[-1]];lim=u if len(M)==1 else (u*M[-1]**2-out[q][M[-2]]*M[-2]**2)/(M[-1]**2-M[-2]**2);R.append(dict(k=q,first=a+1,grids=M,E=lim.tolist(),E_fine=u.tolist()));print(f'k-point {q}: limit E {n}: {lim[c-1]:.5f}, {n+1}: {lim[c]:.5f}')
json.dump(R,open(O,'w'))
