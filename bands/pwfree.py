"""Plane-wave model of ff.py/cover2.py without matrices: the operator is applied with FFTs (products only, as in SPECTRA-RCWA), [eps]^-1 by conjugate gradients, levels next to the gap by block Davidson
started from the dense solution at a low cut-off. Ritz values lie above the levels of the model (Courant-Fischer), the residual bounds the error.
python pwfree.py FILE LINE CUT K[;K..] [LOWCUT]      K = three primitive coordinates; env MG, DEV, NT, TOL, DENSE=1 compares with the full matrix"""
import sys,time
from cover2 import *
import scipy.fft as sf
def cub(lat):
    """cubic reciprocal coordinates (2 pi / a) -> primitive ones: k_prim = k_cub @ cub(lat)"""
    return np.linalg.inv({'sc':np.eye(3),'bcc':1-np.eye(3),'fcc':1-2*np.eye(3)}[lat])
def full_shell(c,kc):
    """number of waves next to c.Nw that ends with a complete shell of |kc+G|: this set is invariant under the threefold axis and, with kc = (1/2,1/2,1/2) (sc) or 0 (fcc), under k -> -k"""
    e=(((torch.as_tensor(kc,device=c.dev)+c.gall)@c.B)**2).sum(-1).round(decimals=9).sort(stable=True)[0].cpu().numpy();j=np.nonzero(np.diff(e)>1e-7)[0]+1;return int(j[abs(j-c.Nw).argmin()])
def crystal(l,cut,dev,M=0):
    n=l['n'];gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6));c=Model(l['lat'],n,l['mode'],cq=cut,gm=gm,pw=(.05,3) if n<60 else (.5,1.6),dev=dev,single=False,M=M);kc=np.full(3,0. if l['lat']=='fcc' else .5)@cub(l['lat'])
    if l['lat']!='bcc':c.Nw=full_shell(c,kc);c.pb=min(c.pb,c.Nw)
    c.fix(kc);return c
def dense(c,q):
    U=c.basis(q[None])[1][0].to(C128);N=c.Nw;H=torch.zeros(2*N,2*N,dtype=C128,device=c.dev)
    for a in range(3):
        for b in range(3):H+=U[a].conj()[:,None]*U[b][None]*c.e[a,b].repeat_interleave(2,0).repeat_interleave(2,1)
    return her(H)
class Free:
    def __init__(s,c,y,R):
        th=c.eh(y,R).to(C128);g=c.gfix;G=int(g.abs().max());s.m=m=sf.next_fast_len(4*G+1);s.R,s.N,s.dev,s.c=R,c.Nw,c.dev,c;S=torch.tensor([m*m,m,1],device=c.dev);s.ig=((g%m)*S).sum(1)
        r=torch.arange(-2*G,2*G+1,device=c.dev);K=torch.zeros(7,m**3,dtype=C128,device=c.dev);x=torch.stack(torch.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);K[:,((x%m)*S).sum(1)]=th[:,((x%c.M)*c.S).sum(1)];K=torch.fft.ifftn(K.view(7,m,m,m),dim=(1,2,3),norm='forward');s.im=float(K.imag.abs().max());K=K.real.contiguous();s.K0=K[0];s.K=[[K[1],K[2],K[3]],[K[2],K[4],K[5]],[K[3],K[5],K[6]]];s.fill=float(th[0][0].real);del th;s.nf=0
    def r(s,c):z=torch.zeros(*c.shape[:-1],s.m**3,dtype=C128,device=s.dev);z[...,s.ig]=c;s.nf+=c.shape[0]*3;return torch.fft.ifftn(z.view(*c.shape[:-1],s.m,s.m,s.m),dim=(-3,-2,-1),norm='forward')
    def g(s,f):s.nf+=f.shape[0]*3;return torch.fft.fftn(f,dim=(-3,-2,-1),norm='forward').flatten(-3)[...,s.ig]
    def A(s,b,tol=1e-9):
        """[eps]^-1 b, every component by conjugate gradients"""
        al=2/(1+s.R);x=al*b;ap=lambda v:s.g((1+(s.R-1)*s.K0)*s.r(v));z=b-ap(x);p=z.clone();n=(z.abs()**2).sum(-1,keepdim=True);b2=(b.abs()**2).sum((-1,-2),keepdim=True).clamp_min(1e-30)
        for _ in range(40):
            if float((n/b2).max())<tol**2:break
            q=ap(p);a=n/(p.conj()*q).sum(-1,keepdim=True).real.clamp_min(1e-300);x=x+a*p;z=z-a*q;o=n;n=(z.abs()**2).sum(-1,keepdim=True);p=z+n/o.clamp_min(1e-300)*p
        else:assert float((n/b2).max())<(10*tol)**2,'conjugate gradients'
        return x
    def setk(s,k):s.q=(torch.as_tensor(k,device=s.dev,dtype=torch.float64)+s.c.gfix)@s.c.B;s.U=s.c.basis(s.q[None])[1][0].view(3,s.N,2);s.q2=(s.q**2).sum(-1).repeat_interleave(2)
    def eta(s,c):
        """matrix of the inverse permittivity applied to vectors c (nv, 3, N)"""
        f=s.r(c);Tc=lambda f:s.g(torch.stack([sum(s.K[a][b]*f[:,b] for b in range(3)) for a in range(3)],1));T0=lambda f:s.g(s.K0*f);Ac=s.A(c);X=c+(1/s.R-1)*T0(f)-Ac;t=Tc(f);return Ac+.5*(t+(1/s.R-1)*T0(s.r(t))-s.A(t)+Tc(s.r(X)))
    def H(s,V,bs=4):
        """rows of V (nv, 2N)"""
        o=[]
        for v in V.split(bs):
            c=torch.einsum('and,vnd->van',s.U.to(C128),v.view(len(v),s.N,2));f=s.r(c);Tc=lambda f:s.g(torch.stack([sum(s.K[a][b]*f[:,b] for b in range(3)) for a in range(3)],1));T0=lambda f:s.g(s.K0*f)
            Ac=s.A(c);X=c+(1/s.R-1)*T0(f)-Ac;t=Tc(f);d=Ac+.5*(t+(1/s.R-1)*T0(s.r(t))-s.A(t)+Tc(s.r(X)));o.append(torch.einsum('and,van->vnd',s.U.to(C128),d).reshape(len(v),-1))
        return torch.cat(o)
    def solve(s,X,n,nt=4,tol=3e-5,it=30,log=None):
        """levels n-nt+1 .. n+nt (counted from 1) from the starting rows X"""
        def orth(W,V=None):
            for _ in range(3):
                if V is not None:W=W-(W@V.mH)@V
                W=W/W.norm(dim=1,keepdim=True);g,u=torch.linalg.eigh(her(W.conj()@W.T));k=g>1e-12*g[-1];W=(u[:,k]/g[k]**.5).T@W
            return W
        V=orth(X);HV=s.H(V);h=1/(1+(s.R-1)*s.fill)*s.q2;j=slice(n-nt,n+nt)
        for i in range(it):
            w,Z=torch.linalg.eigh(her(V.conj()@HV.T));Z=Z[:,j];w=w[j];x=Z.T@V;r=Z.T@HV-w[:,None]*x;rn=r.norm(dim=1)
            if log:log(f'   it {i} basis {len(V)} levels {np.round(w[nt-1:nt+1].cpu().numpy(),7)} residual {float(rn[nt-1]):.1e} {float(rn[nt]):.1e} max {float(rn.max()):.1e}')
            if float(rn[nt-1:nt+1].max())<tol:break
            d=h[None]-w[:,None];d=torch.where(d.abs()<.15,torch.where(d<0,-.15,.15),d);W=orth(r/d,V);V=torch.cat([V,W]);HV=torch.cat([HV,s.H(W)])
        return w.cpu().numpy(),rn.cpu().numpy()
def main():
    F,L,cut,ks=sys.argv[1:5];lc=float(sys.argv[5]) if len(sys.argv)>5 else 3.;dev=ev('DEV','cuda');l=load(F,int(L));l['R']=float(ev('RR',str(l['R'])));y=np.array(l['y']);t=time.time();n=l['n'];say=lambda *a:print(*a,flush=True)
    c0=crystal(l,lc,dev);Fixed.eta(c0,c0.eh(y,l['R']));c=crystal(l,float(cut),dev,int(ev('MG','0')));f=Free(c,y,l['R']);say(f"{l.get('tag')} index {l['R']**.5:.4f} cut {cut} waves {c.Nw} transform grid {c.M} box {f.m} fill {f.fill:.6f} imag {f.im:.0e} low cut {lc} waves {c0.Nw} {time.time()-t:.0f}s")
    code=lambda g:((g+500)*torch.tensor([10**6,10**3,1],device=dev)).sum(1);u,o=code(c.gfix).sort();pos=o[torch.searchsorted(u,code(c0.gfix))];assert (c.gfix[pos]==c0.gfix).all()
    for i,k in enumerate(ks.split(';')):
        t=time.time();k=torch.tensor([float(v) for v in k.split(',')],dtype=torch.float64,device=dev);w,v=torch.linalg.eigh(dense(c0,(k+c0.gfix)@c0.B));nb=min(int(1.5*n)+8,len(w));X=torch.zeros(nb,c.Nw,2,dtype=C128,device=dev);X[:,pos]=v[:,:nb].T.reshape(nb,c0.Nw,2);wl=w[n-1:n+1].cpu().numpy();del v;f.setk(k);f.nf=0;w,r=f.solve(X.view(nb,-1),n,int(ev('NT','4')),float(ev('TOL','3e-5')),log=say if ev('VERB') else None)
        nt=len(w)//2;say('k',[round(float(v),6) for v in k],'low',np.round(wl,7),'| cut',cut,'waves',c.Nw,'levels',np.round(w[nt-1:nt+1],7).tolist(),'residual %.1e %.1e'%(r[nt-1],r[nt]),f'{time.time()-t:.0f}s, {f.nf} transforms')
        if ev('DENSE'):Fixed.eta(c,c.eh(y,l['R']));say('dense',np.round(torch.linalg.eigvalsh(dense(c,f.q))[n-1:n+1].cpu().numpy(),7))
if __name__=='__main__':main()
