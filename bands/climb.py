"""True local extrema of the two edge bands ON THE GRID (verify2.py and zone.py only evaluate the grid at k-points found with plane waves; at kinks of the bands the extremum of the grid lies beside them).
At a k-point k0 all n+16 levels and fields are solved; the operator at k0+d is an exact quadratic form in d, taken between these fields (k.p); its extremum within a small ball gives the next k-point, which is solved in full. A step counts only if the full solution is better.
python climb.py FILE fX ZFILE OUT.jsonl M1,M2,.. D    ZFILE = outputs of zone.py or verify2.py, separated by commas (k-points with levels of the smallest grid). D: starts within D (relative) of either edge. CHAN = channels, DEV = cuda or cpu"""
import inspect
from concurrent.futures import ThreadPoolExecutor
from mp import *
import mp
from rd import read
torch.set_grad_enabled(False);F,L,Z,OUT,Ms,D=sys.argv[1:7];D=float(D);T0=time.time();dev=os.environ.get('DEV','cuda');EDGES=os.environ.get('EDGES','lo,hi').split(',');RHO=float(os.environ.get('RHO','.012'));NB=int(os.environ.get('NB','16'));POOL=ThreadPoolExecutor(int(os.environ.get('NT','60')))
s_=inspect.getsource(Grid.lob);s_=s_.replace('return w.cpu().numpy(),r,i','s.X=X;return w.cpu().numpy(),r,i');assert 's.X=X' in s_;exec('class G2(Grid):\n'+s_,mp.__dict__);G2=mp.G2
put=lambda **k:open(OUT,'a').write(json.dumps(k)+'\n');say=lambda *a:print(*a,f'{time.time()-T0:.0f} s',flush=True)
def full(G,k,h=None):
    """levels and fields at k; h = fields (nb,3,M^3) of a nearby k-point as the start"""
    G.X=None;G.setk(k)
    if h is None:X=G.start(k,R,n+NB)
    else:X=torch.cat([torch.cat([(x*G.e1).sum(1),(x*G.e2).sum(1)],1) for x in (h[i:i+32].to(dev) for i in range(0,len(h),32))])
    w,r,i=G.lob(X,n);del X;torch.cuda.empty_cache() if dev=='cuda' else None;return w,r,i
def kp(G,w):
    """matrices of the quadratic form: A0 diagonal, A1[a] linear, A2[a][b] quadratic part, Q[a][b] what the change of the transverse direction takes from the norm"""
    X=G.X.view(len(G.X),2,-1);nb=len(X);h=X[:,:1]*G.e1+X[:,1:]*G.e2;V=[(1,2),(2,0),(0,1)]
    def u(a,c):                                                                               # curl part: 0 = (k0+G) x h, a = e_a x h
        if a==0:return G.l*(X[c,:1]*G.e2-X[c,1:]*G.e1)
        i,j=V[a-1];o=torch.zeros_like(h[c]);o[:,j]=h[c,i];o[:,i]=-h[c,j];return o
    A=[[None]*4 for _ in range(4)];ch=[slice(i,i+32) for i in range(0,nb,32)]
    for b in range(1,4):
        t=torch.empty(nb,3*G.M**3,dtype=h.dtype,device=h.device)
        for c in ch:x=u(b,c);r=torch.fft.ifftn(x.reshape(len(x),3,G.M,G.M,G.M),dim=(2,3,4),norm='forward');d=torch.stack([sum(G.t[min(i,j),max(i,j)]*r[:,j] for j in range(3)) for i in range(3)],1);t[c]=torch.fft.fftn(d,dim=(2,3,4),norm='forward').reshape(len(x),-1)
        for a in range(b+1):A[a][b]=torch.cat([u(a,c).reshape(-1,3*G.M**3).conj()@t.T for c in ch])
        del t
    m=[h[:,a]/G.l.clamp_min(1e-3) for a in range(3)];Q=[[m[a].conj()@m[b].T for b in range(3)] for a in range(3)];A1=torch.stack([A[0][b]+A[0][b].mH for b in (1,2,3)]);A2=torch.stack([torch.stack([A[a+1][b+1] if a<=b else A[b+1][a+1].mH for b in range(3)]) for a in range(3)])
    o=[np.asarray(w)]+[x.cpu().numpy() for x in (A1,A2,torch.stack([torch.stack(q) for q in Q]))]+[h.cpu()];G.X=None;del h,X,m,A,Q,A1,A2;torch.cuda.empty_cache() if dev=='cuda' else None;return o
def lev(K,d,j):
    """level j of the small problem at the steps d (m,3), cartesian"""
    w,A1,A2,Q=K[:4]
    def one(c):dd=np.outer(c,c);A=np.diag(w).astype(complex)+np.tensordot(c,A1,1)+np.tensordot(dd,A2,2);q=np.tensordot(dd,Q,2)/2;A=A+q@A+A@q;return np.linalg.eigvalsh((A+A.conj().T)/2)[j]
    return np.array(list(POOL.map(one,np.atleast_2d(d))))
def step(K,j,f,rho,rng):
    """best step within the ball: f=+1 highest, -1 lowest"""
    c=np.zeros(3);best=f*float(K[0][j]);r=rho
    for m in (96,64,64,48):
        v=rng.normal(size=(m,3));v*=(rng.random(m)**(1/3)*r/np.linalg.norm(v,axis=1))[:,None];d=c+v;q=np.linalg.norm(d,axis=1);d=d*np.minimum(1,rho/q)[:,None];e=f*lev(K,d,j);i=int(e.argmax())
        if e[i]>best:best,c=e[i],d[i]
        r/=2.5
    return c,f*best
l=max((x for x in read(F) if 'y' in x and 'g' in x),key=lambda x:x['g']);y=np.array(l['y']);R=l['R'];n=l['n'];gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6))
C=Crystal(l['lat'],n,l['mode'],cq=float(os.environ.get('CQ','2.3')),gm=gm,dev=dev,single=False);B=C.B.cpu().numpy();iB=np.linalg.inv(B);rho0=RHO*np.linalg.norm(B,axis=1).mean();zz=[]
for q in Z.split(','):
    v=[x for x in read(q) if 'M' in x and 'lo' in x] if os.path.exists(q) else [];zz+=[x for x in v if x['M']==min(a['M'] for a in v)][-1:]
z=dict(M=min(x['M'] for x in zz));zz=[x for x in zz if x['M']==z['M']];z.update({q:sum((x[q] for x in zz),[]) for q in ('lo','hi','k')});kz=np.array(z['k']);rng=np.random.default_rng(5)
def near(a,b):d=a-b;d=d-np.round(d);e=a+b;e=e-np.round(e);return np.minimum(np.abs(d).max(-1),np.abs(e).max(-1))
P={}
for s,f in (('lo',1),('hi',-1)):
    v=f*np.array(z[s]);i=[]
    for q in np.argsort(-v):
        if v[q]>v.max()-D*abs(v.max()) and (not i or near(kz[q],kz[i]).min()>.002):i.append(q)
    P[s]=[(kz[q],f*v[q]) for q in i]
if os.environ.get('MAXC'):P={s:v[:int(os.environ['MAXC'])] for s,v in P.items()}
say(l['tag'],f"index {R**.5:.4f} {dev}, starts {len(P['lo'])} lower, {len(P['hi'])} upper,");LIM={}
for M in [int(v) for v in Ms.split(',')]:
    G=G2(C,y,R,M);G.eh=C.eh(y,R);res={}
    for s,f,j in (('lo',1,n-1),('hi',-1,n)):
        if s not in EDGES:continue
        c=[]
        for k,e0 in P[s]:                                                                     # one solution at every start, extremum of the small problem nearby
            w,r,i=full(G,k)
            if M==z['M'] and abs(w[j]-e0)>2e-5:sys.exit(f'FRONT CHECK FAILED: level {w[j]} against {e0} at {k}')
            K=kp(G,w);d,p=step(K,j,f,rho0,rng);c.append([f*p,np.array(k),w[j],k+d@iB,p,f*w[j]]);del K;put(tag='start',M=M,edge=s,k=list(map(float,k)),level=float(w[j]),pred=float(p),kn=(k+d@iB).tolist(),res=float(r))
        c.sort(key=lambda x:-x[0]);best=max(x[5] for x in c);say(f'grid {M} {s}: worst start {f*best:.6f}, best of the small problems {f*c[0][0]:.6f};');o=[]
        for pr,k,e,kn,p,_ in c:
            if pr<best-1e-4 or any(near(kn,q[1])<.004 and abs(q[0]-p)<1.5e-5 for q in o):continue        # cannot reach the edge, or the same extremum as before
            k0,e0,rho,m,h=k,e,rho0,0,None
            while m<int(os.environ.get('IT','8')):
                w,r,i=full(G,kn,h);m+=1
                if f*w[j]>f*e0:
                    k0,e0=kn,w[j];K=kp(G,w);h=K[4];d,p=step(K,j,f,rho,rng);kn=k0+d@iB
                    if f*(p-e0)<4e-6:break
                else:
                    rho/=3
                    if h is None:w,r,i=full(G,k0);K=kp(G,w);h=K[4];m+=1
                    d,p=step(K,j,f,rho,rng);kn=k0+d@iB
                    if f*(p-e0)<4e-6 or rho<rho0/10:break
            best=max(best,f*e0);o.append((e0,k0));say(f'  {s} {e:.6f} at {np.round(k,4).tolist()} -> {e0:.6f} at {np.round(k0,4).tolist()}, {m} solutions, residual {r:.0e},');put(tag='climbed',M=M,edge=s,k0=list(map(float,k)),level0=float(e),k=list(map(float,k0)),level=float(e0))
        o.sort(key=lambda q:-f*q[0]);res[s]=o;P[s]=[(q[1],q[0]) for q in o if f*q[0]>best-1.5e-4];LIM.setdefault(s,{})[M]=o
    if len(res)==2:a,b=res['lo'][0][0],res['hi'][0][0];say(f'GRID {M}: edges {a:.6f} {b:.6f} gap {200*(b-a)/(a+b):+.4f} %;');put(tag='edges '+l['tag'],M=M,lower=float(a),upper=float(b),gap=float(200*(b-a)/(a+b)))
    del G;torch.cuda.empty_cache() if dev=='cuda' else None
Q=[int(v) for v in Ms.split(',')]
if len(Q)>1:
    M1,M2=Q[-2:];E={}
    for s,f in (('lo',1),('hi',-1)):
        if s not in LIM:continue
        u=[]
        for e,k in LIM[s][M2]:
            q=min(LIM[s][M1],key=lambda v:near(k,v[1]));q=q[0] if near(k,q[1])<.03 else None
            if q is not None:u.append((e+(e-q)*M1**2/(M2**2-M1**2),k))
        E[s]=max(u,key=lambda x:f*x[0]);say(f'limit {s} {E[s][0]:.6f} at {np.round(E[s][1],4).tolist()} ({len(u)} extrema),')
    if len(E)==2:a,b=E['lo'][0],E['hi'][0];say(f'CLIMB DONE limit of grids {M1}, {M2}: edges {a:.5f} {b:.5f} gap {200*(b-a)/(a+b):+.4f} % (energy),');put(tag='limit '+l['tag'],grids=[M1,M2],lower=float(a),upper=float(b),limit=float(200*(b-a)/(a+b)))
