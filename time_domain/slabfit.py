"""Largest transmission over all lateral Bloch phases against frequency and thickness, and the decay length.
python slabfit.py DESIGN.json DIR     DIR = results of the tasks: *.npz of slab.py (runs with the same grid, width and seed form one set, L = 0 is its reference), edges.json, edges_grid.json. Writes DIR/slab.json"""
import glob,json,os,sys
import numpy as np
D,O=sys.argv[1:3];d=json.load(open(D));a,f0=d['a']*d['f0'],d['f0'];S={};out=[];J=lambda n:json.load(open(f'{O}/{n}')) if os.path.exists(f'{O}/{n}') else {};K=J('edges.json');G={o['N']:o['edges'] for o in J('edges_grid.json')};w=lambda e:f"{e[0]/f0:.5f} to {e[1]/f0:.5f} ({100*(e[1]/e[0]-1):.2f} %)"
def phases(T,m):
    """flux summed over the plane waves of each lateral phase: frequency x MX x MY"""
    I,J=[(v-1)//2 for v in T.shape[1:]];o=np.zeros((len(T),*m));np.add.at(o,(slice(None),(np.arange(-I,I+1)%m[0])[:,None],(np.arange(-J,J+1)%m[1])[None]),T);return o
for n in glob.glob(O+'/*.npz'):z=np.load(n);i=json.loads(str(z['info']));S.setdefault((i['N'],*i['m'],i['seed']),{})[i['L']]=(z['f'],z['T'].astype(float),i)
ed=np.sqrt(d['edges']);print('gap in units of f0, whole zone, FFT-grid program:',w(ed))
for s,R in sorted(S.items()):
    m=s[1:3];f=R[0][0];r=phases(R[0][1],m);Ls=sorted(l for l in R if l);T=np.array([phases(R[l][1],m)/r for l in Ls]);M=T.max((2,3));A=T.mean((2,3));i=R[Ls[0]][2];print(f"\ngrid {s[0]}, {m[0]} x {m[1]} lateral phases, {i['directions']} incident directions, thickness {Ls} cells of {a:.2f} wavelengths, seed {s[3]}; field at the end / largest {[float('%.1e'%R[l][2]['late']) for l in Ls]}")
    if s[0] in G:print('  gap on this grid (time signals at the two k-points of the edges):',w(G[s[0]]))
    k=K.get(f'{m[0]},{m[1]}')
    if k:print('  gap at these lateral phases (plane waves):',w((max(k['lo'])**.5,min(k['hi'])**.5)))
    lo,hi=G.get(s[0],ed);c=np.array([-2*a*(y-x)/np.log(v/u) for x,y,u,v in zip(Ls,Ls[1:],M,M[1:])]).reshape(-1,len(f));print('  f/f0 (* inside the gap): largest T at each thickness | mean T | decay length of the amplitude between them, wavelengths')
    for j in range(0,len(f),4):print(f"  {f[j]/f0:.4f}{'*' if lo<f[j]<hi else ' '} ",' '.join(f'{v:.2e}' for v in M[:,j]),'|',' '.join(f'{v:.2e}' for v in A[:,j]),'|',' '.join(f'{v:.1f}' for v in c[:,j]))
    for x in (.1,.01,1e-3):print(f'  largest T below {x:g}:',', '.join(f"L {l} "+(f"{f[v<x][0]/f0:.4f} to {f[v<x][-1]/f0:.4f}" if (v<x).any() else 'nowhere') for l,v in zip(Ls,M)))
    j=M[-1].argmin();print(f"  deepest point {f[j]/f0:.4f}:",', '.join(f'L {l} {v:.2e}' for l,v in zip(Ls,M[:,j])),'; decay length',', '.join(f'{v:.2f}' for v in c[:,j]),'wavelengths; phase of the largest T',[tuple(int(v) for v in np.unravel_index(t[j].argmax(),m)) for t in T])
    out.append(dict(N=s[0],m=m,seed=s[3],L=Ls,f=(f/f0).tolist(),largest=M.tolist(),mean=A.tolist(),gap=[lo/f0,hi/f0]))
json.dump(out,open(O+'/slab.json','w'))
