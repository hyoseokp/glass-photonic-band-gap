"""Channels that open the closed air bubbles of a crystal: python tables_extra/geometry/make_channels.py crystals/search_format/silica_1.444.jsonl .03 OUT.json [M] [SMALL]
Every bubble larger than SMALL of the cell gets the nearest open air point and its two images under the threefold axis; smaller bubbles are filled. Lengths in cubic periods."""
import sys,json,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","bands"))
import numpy as np,torch
from scipy.ndimage import label
from scipy.spatial import cKDTree
from rd import read
F,R,O=sys.argv[1:4];M=int(sys.argv[4]) if len(sys.argv)>4 else 160;SM=float(sys.argv[5]) if len(sys.argv)>5 else 5e-5;R=float(R)
from ho import *
torch.set_num_threads(2)
torch.set_grad_enabled(False);d=max((x for x in read(F) if 'y' in x),key=lambda x:x['g']);gm=float(d.get('gm') or 1.06);C=Crystal(d['lat'],d['n'],d['mode'],cq=max(2.0,gm+.1),gm=gm,dev='cpu')
A={'sc':np.eye(3),'bcc':np.array([[-1,1,1],[1,-1,1],[1,1,-1]])/2,'fcc':np.array([[0,1,1],[1,0,1],[1,1,0]])/2}[d['lat']];Q=np.asarray(C.b)@A.T;assert np.abs(Q-Q[0,0]*np.eye(3)).max()<1e-9
y=np.array(d['y']);v=y[1:]/np.linalg.norm(y[1:]);a=(v[:C.P] if C.real else v[:C.P]-1j*v[C.P:])/2**.5;z=np.zeros((M,)*3,complex);G=C.G;z[tuple((G%M).T)]=a;z[tuple((-G%M).T)]=a.conj();p=np.fft.ifftn(z,norm='forward').real+y[0]
def parts(a):
    l,k=label(a);t=np.arange(k+1)
    def root(i):
        while t[i]!=i:i=t[i]
        return i
    for ax in range(3):
        P,B=np.take(l,0,ax),np.take(l,-1,ax);m=(P>0)&(B>0)
        for u,w in np.unique(np.c_[P[m],B[m]],axis=0):t[root(u)]=root(w)
    l=np.array([root(i) for i in range(k+1)])[l];n=np.bincount(l.ravel());n[0]=0;return l,n
l,n=parts(p<=0);big=n.argmax();ids=[i for i in np.nonzero(n)[0] if i!=big];o=np.argwhere(l==big)/M;h=(abs(np.linalg.det(A))/M**3)**(1/3);H,B=[],[]
print('fill %.4f, pores: %d pieces, grid step %.4f a'%((p>0).mean(),len(ids)+1,h))
for i in ids:
    q=np.argwhere(l==i)/M;w=np.exp(2j*np.pi*q).mean(0);c=(np.angle(w)/(2*np.pi))%1;q=c+((q-c+.5)%1-.5);c=q.mean(0);x=((o-c+.5)%1-.5+c);e,j=cKDTree(q@A).query(x@A);u=e.argmin();share=n[i]/M**3;V=share*abs(np.linalg.det(A));f=x[u]-c;t=[np.roll(f,s) for s in range(3)];g=[float(np.linalg.norm(s@A)) for s in t]
    print(f'bubble at {np.round(c,4).tolist()} share {share:.6f} radius of the same volume {(3*V/4/np.pi)**(1/3):.4f} a, wall {e[u]-h:.4f} a, end {g[0]:.4f} a from the middle, off the threefold axis {np.abs(c-c.mean()).max():.1e}')
    if share<SM:B.append(dict(c=c.tolist(),r=float(np.linalg.norm((q-c)@A,axis=1).max()+h)));print('   filled, ball of radius %.4f a'%B[-1]['r']);continue
    H.append(dict(c=[float(c.mean())]*3,ends=[((s@A)*(1+(R+.5*h)/g[0])).tolist() for s in t]))
json.dump(dict(A=A.tolist(),radius=R,holes=H,balls=B,file=os.path.basename(F),M=M),open(O,'w'));print(O,len(H),'bubbles opened,',len(B),'filled, channels',sum(len(x['ends']) for x in H))
# check with the channels in place
import ho
ho.CHAN=json.load(open(O));x=np.stack(np.meshgrid(*[np.arange(M)/M]*3,indexing='ij'),-1).reshape(-1,3);u=[w.numpy().reshape((M,)*3) for w in chdist(torch.as_tensor(x))];s=((p>0)|(u[1]>0))&(u[0]>0);l,n=parts(~s);l2,n2=parts(s);print('after: pores %d piece(s), solid %d piece(s), solid taken out %.5f of the cell, fill %.4f'%((n>0).sum(),(n2>0).sum(),((p>0)|(u[1]>0)).mean()-s.mean(),s.mean()))
rot=np.transpose(s,(1,2,0));print('voxels changed by the threefold rotation: with channels %.1e, without %.1e'%((rot!=s).mean(),((p>0)!=np.transpose(p>0,(1,2,0))).mean()))
