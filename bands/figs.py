"""Data for the figures of one design (corrected interface rule): bands along the high-symmetry lines, levels at random k (density of states), gap against the index and against the fill at fixed shape.
python figs.py FILE fX|LINE OUT.npz [CUT]"""
from ff import *
torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False;F,L,OUT=sys.argv[1:4];cq=float(sys.argv[4]) if len(sys.argv)>4 else 2.3;l=[]
for x in open(F):
    try:l.append(json.loads(x))
    except ValueError:pass
l=max(l,key=lambda x:x['g']) if L[0]=='f' else l[int(L)];y=np.array(l['y']);n,R=l['n'],l['R'];q=int(os.environ.get('Q','1'));t=time.time();C=FF(l['lat'],n,l['mode'],cq=cq,gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6)),dev=os.environ.get('DEV','cuda'));C.sym=Sym(C,l['sg']) if l.get('sg') else None;eh=C.eh(y,R)
g,E,P=edges(C,y,R,[8,12] if q else [3],l['E'],m=16,it=12,rnd=400,seed=5);print(l['tag'],'R',R,'gap %.4f %%'%(100*g),'mid %.5f'%E,f'{time.time()-t:.0f}s',flush=True)
s=C.kn*dict(sc=1,bcc=2**(1/3),fcc=4**(1/3))[l['lat']];ib=np.linalg.inv(C.b);pts=dict(bcc=dict(G=(0,0,0),H=(1,0,0),N=(.5,.5,0),P=(.5,.5,.5),M=(.5,-.5,0)),sc=dict(G=(0,0,0),X=(.5,0,0),M=(.5,.5,0),R=(.5,.5,.5)),fcc=dict(G=(0,0,0),X=(1,0,0),W=(1,.5,0),L=(.5,.5,.5),K=(.75,.75,0)))[l['lat']]
path=dict(bcc='GHNGPHMGP',sc='GXMGRXMR',fcc='GXWLGKWX')[l['lat']];ks=[];xs=[];x0=0.;tk=[0.]
for a,b in zip(path[:-1],path[1:]):
    A,B=np.array(pts[a],float),np.array(pts[b],float);m=max(4,int((40 if q else 4)*np.linalg.norm(B-A)));u=np.arange(m)/m;ks+=list(A+u[:,None]*(B-A));xs+=list(x0+u*np.linalg.norm(B-A));x0+=np.linalg.norm(B-A);tk.append(x0)
ks=np.array(ks)/s@ib;nb=min(C.nn,40);wb=C.bands(eh,ks,E,nb,full=True);print('bands',wb.shape,'largest below %.5f smallest above %.5f'%(wb[:,nb-1].max(),wb[:,nb].min()),f'{time.time()-t:.0f}s',flush=True)
rng=np.random.default_rng(3);kr=rng.random((6000 if q else 40,3))-.5;wr=C.bands(eh,kr,E,min(C.nn,40));print('random k',len(kr),'gap there %.4f %%'%(200*(wr[:,wr.shape[1]//2].min()-wr[:,wr.shape[1]//2-1].max())/(2*E)),f'{time.time()-t:.0f}s',flush=True)
def scan(ys,Rs):
    o=[]
    for yy,r in zip(ys,Rs):
        e=E*(1+(R-1)*C.fill(y))/(1+(r-1)*C.fill(yy));v=edges(C,yy,r,[6,9] if q else [3],e,m=12,it=9,rnd=200,seed=1,old=P);o.append((r**.5,C.fill(yy),v[0],v[1]));print('index %.4f fill %.4f gap %+.4f %% mid %.4f'%(o[-1][0],o[-1][1],100*o[-1][2],o[-1][3]),flush=True)
    return np.array(o)
ix=np.array([-.04,-.02,-.01,0,.01,.02,.04,.07,.1,.15,.2,.3,.45,.6,.8,1.05,1.3,1.6,2.])+R**.5;ix=ix[ix>1.05] if q else ix[3:5];sR=scan([y]*len(ix),ix**2)
def shift(d):z=y.copy();z[0]+=d;return z
sF=scan([shift(d) for d in ((-.12,-.08,-.04,-.02,0,.02,.04,.08,.12) if q else (0,.05))],[R]*(9 if q else 2))
np.savez(OUT,tag=l['tag'],R=R,n=n,g=g,E=E,ks=ks,x=xs,ticks=tk,path=path,bands=wb,kr=kr,levels=wr,index=sR,fill=sF,y=y);print('FIGS DONE',f'{time.time()-t:.0f}s',flush=True)
