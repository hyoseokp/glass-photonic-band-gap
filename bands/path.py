"""Levels n-NT+1 .. n+NT along the path of Fig. S3 with pwfree.py. python path.py FILE LINE CUT KS.npy PART/OF OUT.npz [LOWCUT]"""
import sys,time
from pwfree import *
def solve(s,X,n,nt,W,tol=2e-4,it=30):
    """as Free.solve, ends when all levels within the relative distance W of the middle (in energy) have a residual below tol"""
    def orth(W_,V=None):
        for _ in range(3):
            if V is not None:W_=W_-(W_@V.mH)@V
            W_=W_/W_.norm(dim=1,keepdim=True);g,u=torch.linalg.eigh(her(W_.conj()@W_.T));k=g>1e-12*g[-1];W_=(u[:,k]/g[k]**.5).T@W_
        return W_
    V=orth(X);HV=s.H(V);h=1/(1+(s.R-1)*s.fill)*s.q2;j=slice(n-nt,n+nt)
    for i in range(it):
        w,Z=torch.linalg.eigh(her(V.conj()@HV.T));Z=Z[:,j];w=w[j];x=Z.T@V;r=Z.T@HV-w[:,None]*x;rn=r.norm(dim=1);near=(w/E0-1).abs()<W;near[nt-1:nt+1]=True
        if float(rn[near].max())<tol:break
        a=rn>tol/2;d=h[None]-w[a,None];d=torch.where(d.abs()<.15,torch.where(d<0,-.15,.15),d);N=orth(r[a]/d,V);V=torch.cat([V,N]);HV=torch.cat([HV,s.H(N)])
    else:raise RuntimeError('not converged')
    return w.cpu().numpy(),rn.cpu().numpy(),i
F,L,cut,kf,part,out=sys.argv[1:7];lc=float(sys.argv[7]) if len(sys.argv)>7 else 3.;dev=ev('DEV','cuda');NT=int(ev('NT','16'));W=float(ev('WIN','.005'));E0=float(ev('E0','.738157'));i,o=map(int,part.split('/'));l=load(F,int(L));y=np.array(l['y']);n=l['n'];K=np.load(kf);I=np.arange(len(K))[i::o]
c0=crystal(l,lc,dev);Fixed.eta(c0,c0.eh(y,l['R']));c=crystal(l,float(cut),dev);f=Free(c,y,l['R']);code=lambda g:((g+500)*torch.tensor([10**6,10**3,1],device=dev)).sum(1);u,od=code(c.gfix).sort();pos=od[torch.searchsorted(u,code(c0.gfix))];assert (c.gfix[pos]==c0.gfix).all();print(l.get('tag'),l['R']**.5,'waves',c.Nw,'low',c0.Nw,'points',len(I),flush=True);A=[];S=[]
for m in I:
    t=time.time();k=torch.tensor(K[m],dtype=torch.float64,device=dev);w,v=torch.linalg.eigh(dense(c0,(k+c0.gfix)@c0.B));nb=min(int(1.3*n)+NT+8,len(w));X=torch.zeros(nb,c.Nw,2,dtype=C128,device=dev);X[:,pos]=v[:,:nb].T.reshape(nb,c0.Nw,2);del v,w;f.setk(k);w,r,q=solve(f,X.view(nb,-1),n,NT,W);A.append(w);S.append(r)
    print(m,np.round(K[m],4),'levels',np.round(w[NT-1:NT+1],7),'outer',np.round(w[[0,-1]],5),'steps',q,f'{time.time()-t:.0f}s',flush=True)
    if ev('DENSE'):Fixed.eta(c,c.eh(y,l['R']));print('dense',np.abs(torch.linalg.eigvalsh(dense(c,f.q))[n-NT:n+NT].cpu().numpy()-w).round(8))
np.savez(out,i=I,w=np.array(A),r=np.array(S));print('PART DONE',flush=True)
