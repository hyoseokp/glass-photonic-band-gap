"""Limit of a fine grid from the levels of fdtd_bands.py, one-to-one comparison with reference levels (plane waves or the FFT-grid program), band edges, number of levels.
python gapfit.py DESIGN.json REF.json FILES..     lines of all FILES are merged; REF: list of {k, first, E} = k-point number, number of the first band, energies"""
import json,sys
import numpy as np
def match(f,r,c=.03):
    """position of f[0] in the reference list r: smallest scatter of f/r after a common factor; also the scatter of the second best position"""
    b=[]
    for s in range(len(r)-len(f)+1):
        q=f/r[s:s+len(f)]-1
        if abs(q.mean())<c:b.append((q.std(),s))
    b.sort();return b[0][1],b[0][0],b[1][0] if len(b)>1 else np.inf
def limit(N,F):
    """f = f0 + a/N^2 + b/N^4 through the three finest grids (a/N^2 for two); F = grids x levels. Returns f0 and the distance to the two-grid value"""
    N=np.array(N,float);x=N**-2.;g=lambda i,m:np.linalg.lstsq(np.stack([x[i]**p for p in range(m)],1),F[i],rcond=None)[0][0]
    if len(N)==1:return F[0],np.full(len(F[0]),np.nan)
    a=g(slice(-2,None),2);b=g(slice(-3,None),3) if len(N)>2 else None;return (a,np.full(len(a),np.nan)) if b is None else (b,abs(b-a))
def window(o,w):f=np.array(o['f']);return f[abs(f/o['f0']-1)<w]
if __name__=='__main__':
    d=json.load(open(sys.argv[1]));R={r['k']:r for r in json.load(open(sys.argv[2]))};L=[json.loads(x) for n in sys.argv[3:] for x in open(n)];n0=d['n'];lo,hi=[],[];w=.035;bad=[]
    for q in sorted({o['k'] for o in L}):
        S=sorted((o for o in L if o['k']==q),key=lambda o:o['N']);r=np.array(R[q]['E'])**.5;first=R[q]['first'];F,B=[],[];print(f"k-point {q} (number {d['number'][q]} of the 32) {np.round(d['k_prim'][q],5).tolist()}")
        for o in S:
            f=window(o,w);s,a,b=match(f,r);bad+=[(q,o['N'])] if b<2*a else [];F.append(f);B.append(first+s);v=f/r[s:s+len(f)];print(f"  N {o['N']:3d}: {len(f)} levels in f0 (1 +- {w}), bands {first+s}..{first+s+len(f)-1}, against the reference: factor {v.mean():.5f}, scatter {a:.1e} (next best assignment {b:.1e}{', NOT UNIQUE' if b<2*a else ''}), largest {abs(v/v.mean()-1).max():.1e}; band {n0}: {f[n0-B[-1]]**2:.5f}, {n0+1}: {f[n0+1-B[-1]]**2:.5f}; growth < {o['growth']:.0e}, rest {o['rest']:.0e}")
        a=max(B);b=min(x+len(f) for x,f in zip(B,F));N=[o['N'] for o in S];M=np.array([f[a-x:b-x] for x,f in zip(B,F)]);g,e=limit(N,M);v=g/r[a-first:b-first];i=n0-a;lo.append((g[i]**2,q));hi.append((g[i+1]**2,q))
        print(f"  limit: bands {a}..{b-1}, against the reference: factor {v.mean():.5f}, scatter {v.std():.1e}, largest {abs(v/v.mean()-1).max():.1e}; E {n0}: {g[i]**2:.5f} (+- {2*g[i]*e[i]:.5f}), E {n0+1}: {g[i+1]**2:.5f} (+- {2*g[i+1]*e[i+1]:.5f}); given {d['lo'][q]:.5f} {d['hi'][q]:.5f}; h^2 term of f {np.mean((M[-1]/g-1)*N[-1]**2):.2f} / N^2")
    l,h=max(lo),min(hi);print(f'NO EDGES: band numbers not unique at (k-point, N) {bad}, take finer grids' if bad else f'EDGES over {len(lo)} k-points: lower {l[0]:.5f} (k-point {l[1]}), upper {h[0]:.5f} (k-point {h[1]}), gap {200*(h[0]-l[0])/(h[0]+l[0]):+.3f} % in energy, {100*(h[0]-l[0])/(h[0]+l[0]):+.3f} % in frequency; expected {max(d["lo"]):.5f} {min(d["hi"]):.5f}')
