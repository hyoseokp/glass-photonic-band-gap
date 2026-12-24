"""Grid limit of the gap at ALL separate extrema of the two edge bands, not only at the 16 worst points of each: whole-zone search with plane waves (edges of ho.py, corrected interface rule), extrema closer than .03 taken once, every one whose level lies within D (relative) of an edge goes to the first FFT grid, those still within D there to the next grids.
python zone.py FILE fX OUT.jsonl CUT KGRIDS RND D M,M     CHAN = channels as in verify2.py"""
from mp import *
from ff import FF
from rd import read
torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False;F,L,OUT,cut,NK,rnd,D,Ms=sys.argv[1:9];D=float(D);t=time.time();dev=os.environ.get('DEV','cuda')
l=max((x for x in read(F) if 'y' in x and 'g' in x),key=lambda x:x['g']);y=np.array(l['y']);R=l['R'];gm=float(l.get('gm') or (1.06 if l['n']>60 else 1.25 if l['n']>20 else 1.6));put=lambda **k:open(OUT,'a').write(json.dumps(k)+'\n')
C=FF(l['lat'],l['n'],l['mode'],cq=float(cut),gm=gm,pw=tuple(float(v) for v in os.environ.get('PW','.62,1.42').split(',')),dev=dev);C.sym=Sym(C,l['sg']) if l.get('sg') else None
g,E,_=edges(C,y,R,[int(v) for v in NK.split(',')],l['E'],m=int(os.environ.get('MA','128')),it=12,rnd=int(rnd),seed=11,raw=8);eh=C.eh(y,R);K=[];S=[];tot=[]
for b,p in enumerate(C.ext):
    w=C.bands(eh,p,E)[:,b];s=(w.max()-w if b==0 else w-w.min())/E;q=[]
    for i in np.argsort(s):
        if s[i]<D and (not q or near(p[i],p[q]).min()>.03):q.append(i)
    K+=[p[i] for i in q];S+=[s[i] for i in q];tot.append(len(q))
print(f"{l['tag']} index {R**.5:.4f} cut {cut} ({C.Nw} waves): gap {100*g:+.4f} % (energy), separate extrema within {D:g} of the edges: {tot[0]} lower, {tot[1]} upper, {time.time()-t:.0f} s",flush=True);put(tag=l['tag'],cut=float(cut),g=g,E=E,ext=tot,D=D);del C,eh;torch.cuda.empty_cache()
K=np.array(K);C=Crystal(l['lat'],l['n'],l['mode'],cq=2.3 if dev=='cuda' else 1.7,gm=gm,dev=dev,single=False);W={}
for M in [int(v) for v in Ms.split(',')]:
    G=Grid(C,y,R,M);G.eh=C.eh(y,R);w=[]
    for k in K:G.setk(k);e,r,i=G.lob(G.start(k,R,C.n+16),C.n);w.append([e[C.n-1],e[C.n],r])
    w=np.array(w);lo,hi=w[:,0],w[:,1];a,b=lo.max(),hi.min();W[M]=(K,w);put(tag='zone '+l['tag'],M=M,R=R,n=C.n,lo=lo.tolist(),hi=hi.tolist(),k=K.tolist(),gap=200*(b-a)/(a+b));print(f'grid {M}: {len(K)} k-points, edges {a:.5f} {b:.5f} gap {200*(b-a)/(a+b):+.4f} %, residual {w[:,2].max():.1e}, {time.time()-t:.0f} s',flush=True);del G;torch.cuda.empty_cache();K=K[(lo>a*(1-D))|(hi<b*(1+D))]
A,B=sorted(W)[-2:];ka,wa=W[A];kb,wb=W[B];j=[int(np.abs(ka-k).sum(1).argmin()) for k in kb];u=(wb[:,:2]*B**2-wa[j,:2]*A**2)/(B**2-A**2);a,b=u[:,0].max(),u[:,1].min();print(f'ZONE DONE limit of grids {A}, {B} at {len(kb)} k-points: edges {a:.5f} {b:.5f} gap {200*(b-a)/(a+b):+.4f} % (energy), at {kb[u[:,0].argmax()].round(4).tolist()} and {kb[u[:,1].argmin()].round(4).tolist()}, {time.time()-t:.0f} s',flush=True)
put(tag='limit '+l['tag'],grids=[A,B],lower=a,upper=b,limit=200*(b-a)/(a+b))
