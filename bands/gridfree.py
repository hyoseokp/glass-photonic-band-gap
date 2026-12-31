"""Levels next to the gap on the real-space grid of mp.py (field on M^3 points, inverse permittivity tensor averaged over every voxel) for cells too large for its block of all lower states.
The operator is that of mp.Grid. Only the levels n-NT+1 .. n+NT are iterated (block Davidson with Rayleigh-Ritz); the lower states are represented in the space V_L of the lowest nb states of the same operator
restricted to the plane waves below the cut-off HC (found with a small box from the dense solution below LOWCUT), stored by their few coefficients. Ritz values lie above the levels of the grid operator, the residual bounds the error.
python gridfree.py FILE LINE KS.npy PART/OF OUT.jsonl M1,M2,.. [LOWCUT]     KS: primitive coordinates; env DEV, NT, TOL, IT, WMAX, NB (nb / n), HC, BI"""
import sys,time,json,os
from pwfree import *
import mp
C128=torch.complex128;BS=int(ev('BS','4'))
class GF(mp.Grid):
    def prep(s,g0):
        """Fourier components of the tensor, positions of the low waves"""
        s.S=torch.tensor([s.M**2,s.M,1],device=s.dev);s.g0=g0;s.pos=((g0%s.M)*s.S).sum(1);s.p2=torch.cat([s.pos,s.pos+s.M**3]);s.ti=float(sum(s.t[i,i].mean() for i in range(3)))/3
        N=len(g0);s.th={};ix=None
        for a in s.t:s.th[a]=torch.fft.fftn(s.t[a].to(C128),norm='forward').reshape(-1)
    def low(s,i):
        """dense operator between the waves g0[i]"""
        p=s.pos[i];e1,e2,l=s.e1[:,p],s.e2[:,p],s.l[p];N=len(l);B=torch.stack([l*e2,-l*e1],1).to(C128);H=torch.zeros(2*N,2*N,dtype=C128,device=s.dev);g=s.g0[i];ix=torch.zeros(N,N,dtype=torch.long,device=s.dev)
        for a in range(3):ix=ix*s.M+(g[:,None,a]-g[None,:,a])%s.M
        for i in range(3):
            for j in range(3):
                T=s.th[min(i,j),max(i,j)][ix]
                for p in range(2):
                    for q in range(2):H[p*N:(p+1)*N,q*N:(q+1)*N]+=B[i,p][:,None]*T*B[j,q][None]
        return her(H)
    def box(s):
        """the operator between the waves g0 on a small box: products are exact for all differences of two of these waves"""
        G=int(s.g0.abs().max());assert 4*G<s.M;m=s.mb=sf.next_fast_len(4*G+1);r=torch.arange(-2*G,2*G+1,device=s.dev);x=torch.stack(torch.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);S=torch.tensor([m*m,m,1],device=s.dev);i=((x%m)*S).sum(1);j=((x%s.M)*s.S).sum(1);s.tb={}
        for a in s.th:z=torch.zeros(m**3,dtype=C128,device=s.dev);z[i]=s.th[a][j];s.tb[a]=torch.fft.ifftn(z.view(m,m,m),norm='forward').real.contiguous()
        s.pb=((s.g0%m)*S).sum(1);s.th=None
    def h0(s,X,bs=64):
        """rows X (nv, 2 N0)"""
        l,e1,e2=s.l[s.pos],s.e1[:,s.pos],s.e2[:,s.pos];m=s.mb;o=[]
        for x in X.split(bs):
            x=x.view(len(x),2,-1);z=torch.zeros(len(x),3,m**3,dtype=C128,device=s.dev);z[:,:,s.pb]=l*x[:,:1]*e2-l*x[:,1:]*e1;z=torch.fft.ifftn(z.view(-1,3,m,m,m),dim=(2,3,4),norm='forward');z=torch.stack([sum(s.tb[min(i,j),max(i,j)]*z[:,j] for j in range(3)) for i in range(3)],1);z=torch.fft.fftn(z,dim=(2,3,4),norm='forward').flatten(2)[:,:,s.pb];o.append(torch.stack([l*(e2*z).sum(1),-l*(e1*z).sum(1)],1).flatten(1))
        return torch.cat(o)
    def base(s,i,nb,it,log=None):
        """lowest nb states between the waves g0 (columns): dense solution between the waves g0[i], then block Davidson steps for all of them"""
        w,v=torch.linalg.eigh(s.low(i));N=len(s.g0);n0=len(i);V=torch.zeros(nb,2*N,dtype=C128,device=s.dev);V[:,torch.cat([i,i+N])]=v[:,:nb].T;del v;s.box();HV=s.h0(V);l2=torch.cat([s.l[s.pos]**2]*2)*s.ti
        for q in range(it+1):
            w,Z=torch.linalg.eigh(her(V.conj()@HV.T));Z=Z[:,:nb];w=w[:nb];x=Z.T@V;hx=Z.T@HV;R=hx-w[:,None]*x
            if log:log(f'   base {q} rows {len(V)} residual max {float(R.norm(dim=1).max()):.1e} mean {float(R.norm(dim=1).mean()):.1e} levels {float(w[s.n-1]):.6f} {float(w[s.n]):.6f}')
            if q==it:break
            d=l2[None]-w[:,None];R/=torch.where(d.abs()<.15,torch.where(d<0,-.15,.15),d)
            if q%2==0:V,HV=x,hx                                                               # basis of at most three blocks
            for _ in range(3):R=R-(R@V.mH)@V;R=R/R.norm(dim=1,keepdim=True).clamp_min(1e-300);g,u=torch.linalg.eigh(her(R.conj()@R.T));k=g>1e-10*g[-1];R=(u[:,k]/g[k]**.5).T@R
            V=torch.cat([V,R]);HV=torch.cat([HV,s.h0(R)])
        return torch.linalg.qr(x.T)[0]
    def solve(s,VL,hL,W,n,nt,tol,it,wmax,log=None):
        """VL (2 N0, nb) orthonormal coefficients, hL the operator between them, W starting rows (nv, 2 M^3) or None"""
        D=2*s.M**3;h=torch.cat([s.l**2,s.l**2])*s.ti;j=slice(n-nt,n+nt);nb=VL.shape[1];wd=slice(n-int(ev('KB','4'))*nt,n+2*nt);Zk=None
        def orth(X,Y=None):
            for _ in range(3):
                X[:,s.p2]-=(X[:,s.p2]@VL.conj())@VL.T
                if Y is not None:X=X-(X@Y.mH)@Y
                X=X/X.norm(dim=1,keepdim=True).clamp_min(1e-300);g,u=torch.linalg.eigh(her(X.conj()@X.T));k=g>1e-10*g[-1];X=(u[:,k]/g[k]**.5).T@X
            return X
        mx=max(wmax,0 if W is None else len(W))+2*nt;B=torch.empty(mx,D,dtype=C128,device=s.dev);m=0;K=torch.zeros(nb+mx,nb+mx,dtype=C128,device=s.dev);K[:nb,:nb]=hL       # rows B[:m] = W; H W is not kept, only its products
        def add(Q,m):
            HQ=s.H(Q,BS);e=m+len(Q);B[m:e]=Q;c=VL.mH@HQ[:,s.p2].T;K[:nb,nb+m:nb+e]=c;K[nb+m:nb+e,:nb]=c.mH;c=torch.cat([B[i:min(i+16,e)].conj()@HQ.T for i in range(0,e,16)]);K[nb:nb+e,nb+m:nb+e]=c;K[nb+m:nb+e,nb:nb+e]=c.mH;K[nb+m:nb+e,nb+m:nb+e]=her(c[m:]);return e
        def turn(q,m):
            for i in range(0,D,2**22):B[:q.shape[1],i:i+2**22]=q.T@B[:m,i:i+2**22]
            e=q.shape[1];c=K[:nb,nb:nb+m]@q;h2=her(q.mH@K[nb:nb+m,nb:nb+m]@q);K[:nb,nb:nb+e]=c;K[nb:nb+e,:nb]=c.mH;K[nb:nb+e,nb:nb+e]=h2;return e
        if W is not None:W=orth(W);m=add(W,0);del W
        for i in range(it):
            w,Z=torch.linalg.eigh(K[:nb+m,:nb+m]);Zk=Z[nb:,wd].clone();Z=Z[:,j].clone();w=w[j];x=Z[nb:].T@B[:m] if m else torch.zeros(2*nt,D,dtype=C128,device=s.dev);x[:,s.p2]+=(VL@Z[:nb]).T
            r=s.H(x,BS)-w[:,None]*x;del x;rn=r.norm(dim=1)
            if log:log(f'   it {i} basis {nb}+{m} levels {w[nt-1]:.8f} {w[nt]:.8f} residual {float(rn[nt-1]):.1e} {float(rn[nt]):.1e} max {float(rn.max()):.1e}')
            if float(rn[nt-1:nt+1].max())<tol:break
            if m+2*nt>wmax and m>Zk.shape[1]:m=turn(torch.linalg.svd(Zk)[0][:,:Zk.shape[1]],m)            # keep the W parts of the Ritz vectors around the gap
            for v in range(2*nt):d=h-w[v];r[v]/=torch.where(d.abs()<.15,torch.where(d<0,-.15,.15),d)
            Q=orth(r,B[:m] if m else None);del r;m=add(Q,m);del Q
        return w.cpu().numpy(),rn.cpu().numpy(),None,i
def main():
    F,L,kf,part,OUT,Ms=sys.argv[1:7];lc=float(sys.argv[7]) if len(sys.argv)>7 else 2.5;dev=ev('DEV','cuda');NT=int(ev('NT','4'));i0,o=map(int,part.split('/'));l=load(F,int(L));y=np.array(l['y']);R=l['R'];n=l['n'];t0=time.time();say=lambda *a:print(*a,f'[{time.time()-t0:.0f}s]',flush=True)
    c=crystal(l,lc,dev);cd=crystal(l,float(ev('HC','4.5')),dev);g0=cd.gfix;del cd;code=lambda g:((g+500)*torch.tensor([10**6,10**3,1],device=dev)).sum(1);u,od=code(g0).sort();il=od[torch.searchsorted(u,code(c.gfix))];assert (g0[il]==c.gfix).all();Ks=np.load(kf) if kf.endswith('npy') else np.array([[float(v) for v in k.split(',')] for k in kf.split(';')]);I=np.arange(len(Ks))[i0::o];Ms=[int(m) for m in Ms.split(',')];keep={};say(l.get('tag'),'index %.6f'%R**.5,'low waves',len(g0),'points',len(I))
    for m,M in enumerate(Ms):
        G=GF(c,y,R,M);G.n=n;G.prep(g0);th=G.th;say(f'grid {M} fill {G.fill:.6f}')
        for i in I:
            k=Ks[i];t=time.time();G.setk(k);G.th=th;vb=say if ev('VERB') else None
            if i not in keep:VL=G.base(il,int(float(ev('NB','1.2'))*n)+8,int(ev('BI','6')),vb);keep[i]=VL.cpu() if len(Ms)>1 else 0
            else:VL=keep[i].to(dev);G.box()
            hL=her(VL.mH@G.h0(VL.T.contiguous()).T);tl=time.time()-t;W=None;w,r,Y,q=G.solve(VL,hL,W,n,NT,float(ev('TOL','3e-5')),int(ev('IT','40')),int(ev('WMAX','64')),say if ev('VERB') else None);del W,hL
            del VL,Y;ok=bool(r[NT-1:NT+1].max()<float(ev('TOL','3e-5')));open(OUT,'a').write(json.dumps(dict(i=int(i),k=list(map(float,k)),M=M,lo=float(w[NT-1]),hi=float(w[NT]),w=w.tolist(),r=r.tolist(),ok=ok))+'\n')
            say(i,np.round(k,5).tolist(),'M',M,f'levels {w[NT-1]:.8f} {w[NT]:.8f} residual {r[NT-1]:.0e} {r[NT]:.0e} steps {q}{"" if ok else " NOT CONVERGED"} low {tl:.0f}s all {time.time()-t:.0f}s')
            if dev=='cuda':say(f'   memory {torch.cuda.max_memory_allocated()/1e9:.1f} GB');torch.cuda.empty_cache()
        del G,th
    say('PART DONE')
if __name__=='__main__':main()
