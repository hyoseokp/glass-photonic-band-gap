"""Band edges of a crystal after every closed air bubble has been joined to the open air by straight round channels, on the FFT grid: python channel.py FILE.jsonl VER.jsonl OUT.jsonl M,M RADIUS[,RADIUS] [NK]
RADIUS in units of the cubic period. The channels run from the middle of the bubble to the nearest points of the open air, one for every direction the symmetry gives. FILE = search file (best line), VER = file of verify2.py with the extremal k-points; the NK k-points that matter most are used. GEO=1: geometry only."""
import json,os,sys,time
H=os.path.dirname(os.path.abspath(__file__))+'/';sys.path[:0]=[H]
import numpy as np,torch
from scipy.ndimage import label
from scipy.spatial import cKDTree
RAD=[0.];CELL=[None]
def carve(f,sub):
    F=f.cpu().numpy()/sub**3;M=len(F);A=CELL[0];a=F<.5;l,k=label(a);p=np.arange(k+1);h=(abs(np.linalg.det(A))/M**3)**(1/3)
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    for ax in range(3):
        P,B=np.take(l,0,ax),np.take(l,-1,ax);m=(P>0)&(B>0)
        for u,v in np.unique(np.c_[P[m],B[m]],axis=0):p[root(u)]=root(v)
    l=np.array([root(i) for i in range(k+1)])[l];n=np.bincount(l.ravel());n[0]=0;big=n.argmax();ids=[i for i in np.nonzero(n)[0] if i!=big];cov=np.zeros(F.shape);S=np.stack(np.meshgrid(*[np.arange(-1,2)]*3,indexing='ij'),-1).reshape(-1,3);G=np.stack(np.meshgrid(*[np.arange(M)/M]*3,indexing='ij'),-1).reshape(-1,3)
    o=np.argwhere(l==big)/M
    for i in ids:
        q=np.argwhere(l==i)/M;z=np.exp(2j*np.pi*q).mean(0);c=(np.angle(z)/(2*np.pi))%1;q=c+((q-c+.5)%1-.5);c=q.mean(0);x=((o-c+.5)%1-.5+c);d,j=cKDTree(q@A).query(x@A);e=d.min();t=np.nonzero(d<e+.8*h)[0];ends=[]                       # nearest points of the open air
        for u in t[np.argsort(d[t])]:
            v=(x[u]-q[j[u]])@A;w=(x[u]-c)@A;w=w/np.linalg.norm(w)
            if all(w@y[1]<.9 for y in ends):ends.append((x[u]@A,w))
        print(f'bubble at {np.round(c,3).tolist()}, {n[i]} voxels ({n[i]/M**3:.5f} of the cell), wall to the open air {e-h:.4f} a, channels {len(ends)}, lengths from the middle',[round(float(np.linalg.norm(y[0]-c@A)),4) for y in ends],flush=True)
        g=((G-c+.5)%1-.5+c)@A
        for y,w in ends:
            b=y+w*(RAD[0]+h);s=b-c@A;u=np.clip((g-c@A)@s/(s@s),0,1);cov=np.maximum(cov,np.clip((RAD[0]-np.linalg.norm(g-c@A-u[:,None]*s,axis=1))/h+.5,0,1).reshape(F.shape))
    N=F*(1-cov);print('channel radius %.3f a, solid taken out %.5f of the cell'%(RAD[0],(F-N).mean()),flush=True);return torch.as_tensor(N*sub**3,device=f.device,dtype=f.dtype)
s=open(H+'mp.py',encoding='utf-8').read();a="        f/=sub**3;";assert s.count(a)==1;s=s.replace(a,"        f=carve(f,sub)\n"+a);g={'__name__':'mpc','carve':carve};exec(compile(s,'mp_channel','exec'),g)
from rd import read
F,V,O,M,R=sys.argv[1:6];nk=int(sys.argv[6]) if len(sys.argv)>6 else 12
d=max((x for x in read(F) if 'y' in x),key=lambda x:x['g']);v=[x for x in read(V) if x.get('M')==64][-1];lo,hi,k=map(np.array,(v['lo'],v['hi'],v['k']));o=np.argsort(np.minimum((lo.max()-lo)/lo.max(),(hi-hi.min())/hi.min()))[:nk]
torch.set_grad_enabled(False);gm=float(d.get('gm') or 1.06);C=g['Crystal'](d['lat'],d['n'],d['mode'],cq=max(2.0,gm+.1),gm=gm,dev=os.environ.get('DEV','cuda'));CELL[0]={'sc':np.eye(3),'bcc':np.array([[-1,1,1],[1,-1,1],[1,1,-1]])/2,'fcc':np.array([[0,1,1],[1,0,1],[1,1,0]])/2}[d['lat']]
B=np.asarray(C.B if not torch.is_tensor(C.B) else C.B.cpu());Q=B@CELL[0].T;print('cell check, must be a multiple of the unit matrix:',np.round(Q/Q[0,0],6).tolist(),flush=True)
print(d['tag'],d['n'],'index %.4f'%d['R']**.5,'stored lines',len(o),'k-points; unchanged, grid 64: lower %.5f upper %.5f'%(lo[o].max(),hi[o].min()),flush=True)
for r in map(float,R.split(',')):
    RAD[0]=r;t=time.time()
    if os.environ.get('GEO'):
        for m in map(int,M.split(',')):g['Grid'](C,np.array(d['y']),d['R'],m)
        continue
    r_=g['edge_check'](C,np.array(d['y']),d['R'],k[o],[int(m) for m in M.split(',')],O,log=print,tag='channel %.3f'%r);print('RADIUS',r,r_,'%.0f s'%(time.time()-t),flush=True)
