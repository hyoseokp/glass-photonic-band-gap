# Second solver: all plane waves in the largest sphere of an M^3 FFT grid (10^5-10^6 waves), eps^-1 as a tensor averaged over each
# voxel (1/eps averaged along the surface normal, eps averaged along the surface), block Davidson for the bands around the gap with
# the dense matrix of a small plane-wave set (exact inverse) plus a diagonal for all other waves as preconditioner.
import os
os.environ.setdefault("OMP_NUM_THREADS","8")
import fc_lib as fl, numpy as np, time, json, sys, scipy.fft as sfft
P=2*np.pi; NT=int(os.environ["OMP_NUM_THREADS"])
class Grid:
    def __init__(s,M,A,R,n,f,gr):
        """f: solid fraction per voxel, gr: Cartesian normal direction (any length) on the M^3 primitive grid."""
        s.M=M; s.A=A; s.R=R; s.n=n; s.G=P*np.linalg.inv(A).T; s.kn2=(3*np.pi**2*n/abs(np.linalg.det(A)))**(2/3) if n else 1.
        ia=1/(1+(R-1)*f); ai=1+(1/R-1)*f; w=(ai-ia)/((gr**2).sum(0)+1e-30); w[(f<=0)|(f>=1)]=0
        s.T={(a,b):(w*gr[a]*gr[b]+(ia if a==b else 0)) for a in range(3) for b in range(a,3)}; s.fill=f.mean(); s.mean_ie=float(ia.mean()); s.T={k:v.astype(np.float32) for k,v in s.T.items()}
    @classmethod
    def crystal(cls,name,M,channels=None):
        lv=fl.Level(name); L,g=lv.grid(M,mean=True); f=fl.plane_frac(L,g/M); gr=np.einsum('ai,ixyz->axyz',np.linalg.inv(lv.A),g)
        if channels is not None:
            l2,g2=fl.channel_level(channels,M); f2=fl.plane_frac(l2,np.einsum('ia,axyz->ixyz',lv.A,g2)/M); use=(f2>0)&(f2<1)&(np.abs(l2)<np.abs(L)/np.sqrt((gr**2).sum(0)+1e-9)); gr=np.where(use[None],g2,gr); f=f*f2
        return cls(M,lv.A,lv.eps,lv.n,f,gr)
    def setk(s,k):
        M=s.M; r=np.fft.fftfreq(M,1./M); m=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3); q=k+m@s.G; gm=np.pi*M/np.linalg.norm(s.A,axis=1).max()-np.linalg.norm(k)-1e-9
        s.idx=np.flatnonzero((q**2).sum(1)<gm**2); q=q[s.idx]; s.m=np.rint(m[s.idx]).astype(int); qn=np.linalg.norm(q,axis=1)
        qh=np.where(qn[:,None]>1e-9,q/np.maximum(qn,1e-9)[:,None],np.array([[0,0,1.]])); a=np.where(np.abs(qh[:,[2]])<0.9,np.array([[0,0,1.]]),np.array([[1.,0,0]]))
        u=np.cross(a,qh); u/=np.linalg.norm(u,axis=1)[:,None]; s.U=(qn[:,None]*u).T; s.W=(qn[:,None]*np.cross(qh,u)).T; s.U=s.U.astype(np.float32); s.W=s.W.astype(np.float32); s.q2=qn**2; s.N=len(q); s.look=np.full(M**3,-1); s.look[s.idx]=np.arange(s.N); return s
    def where(s,m): m=m%s.M; return s.look[(m[:,0]*s.M+m[:,1])*s.M+m[:,2]]
    def apply(s,x):
        M=s.M; F=np.zeros((3,M**3),np.complex64); F[:,s.idx]=s.U*x[:s.N]+s.W*x[s.N:]; F=sfft.ifftn(F.reshape(3,M,M,M),axes=(1,2,3),workers=NT,overwrite_x=True)
        E=np.stack([sum(s.T[min(a,b),max(a,b)]*F[b] for b in range(3)) for a in range(3)]); E=sfft.fftn(E,axes=(1,2,3),workers=NT,overwrite_x=True).reshape(3,-1)[:,s.idx]
        return np.concatenate([(s.U*E).sum(0),(s.W*E).sum(0)])
def inner(c,k,N1,me,E0,nv):
    """Dense problem of the N1 innermost waves: LU of H-shift, nv eigenvectors on each side of the gap centre E0 (units 1/a^2)."""
    m=c.waves(k,N1); H=c.ham(k,m,me,np.complex64); n=c.n
    w,Z=fl.sla.eigh(H,subset_by_index=[n-nv,n+nv-1],driver='evr',check_finite=False); s=0.5*(w[nv-1]+w[nv]); H=np.asfortranarray(H); H[np.diag_indices(2*len(m))]-=np.complex64(s)
    return m,w,Z.astype(complex),fl.sla.lu_factor(H,overwrite_a=True,check_finite=False),s
def bands(g,k,inn,nv=3,tol=8e-6,itmax=14,x0=None,verbose=False,keep=False):
    """Energies (units k_n^2) of the bands n-nv+1..n+nv for the grid g at k; inn = inner(...)."""
    g.setk(k); m,w,Z,lu,s=inn; pos=g.where(m); assert pos.min()>=0; ii=np.concatenate([pos,pos+g.N]); N1=len(m)
    # the inner set uses the same polarisation vectors (same formula of k+G)
    C64=np.complex64; m0=2*nv; n2=2*g.N; V=np.zeros((n2,m0*(itmax+1)),C64,order='F'); AV=np.zeros_like(V); v0=np.zeros((n2,m0),C64)
    if x0 is None: v0[ii]=Z
    else:
        a=g.where(x0[0]); ok=a>=0; n0=len(a); v0[a[ok]]=x0[1][:n0][ok]; v0[a[ok]+g.N]=x0[1][n0:][ok]
    dag=lambda B: B.conj().T; ap=lambda B: np.stack([g.apply(v) for v in B.T],1); d=(np.concatenate([g.q2,g.q2])*g.mean_ie).astype(np.float32); w2=(1/np.maximum(d,s)).astype(np.float32)[:,None]
    tau=s if x0 is None else x0[2]; Eo=np.zeros(2); quiet=0; nc=0; t=np.linalg.qr(v0)[0]; mats=[np.zeros((V.shape[1],)*2,complex) for _ in range(4)]; T,aa,av,vv=mats; Xo=None
    for it in range(itmax):
        At=ap(t); e=nc+m0; V[:,nc:e]=t; AV[:,nc:e]=At; td=dag(t); wa=dag(At*w2); wv=dag(t*w2); Vc,Ac=V[:,:e],AV[:,:e]
        # Gram matrices: T=V'AV, aa=(AV)'w2 AV, av=(AV)'w2 V, vv=V'w2 V ; only the new rows and columns are computed
        for G_,row in ((T,td@Ac),(aa,wa@Ac),(vv,wv@Vc)): G_[nc:e,:e]=row; G_[:e,nc:e]=dag(row)
        av[nc:e,:e]=wa@Vc; av[:e,nc:e]=dag(wv@Ac); nc=e; H=T[:nc,:nc]; H=0.5*(H+dag(H)); av_=av[:nc,:nc]; C=aa[:nc,:nc]-tau*(av_+dag(av_))+tau**2*vv[:nc,:nc]
        # refined extraction (interior bands): keep the directions with the smallest preconditioned residual at the shift tau, Rayleigh-Ritz inside them
        Yp=np.linalg.eigh(0.5*(C+dag(C)))[1][:,:m0+3]; th,Y=np.linalg.eigh(dag(Yp)@H@Yp); Y=Yp@Y; pick=[]
        ov=np.abs(Y[:m0])**2 if Xo is None else np.abs(dag(Xo)@Y[:len(Xo)])**2      # V is orthonormal: overlaps from coefficients
        for j in range(m0):         # follow the states by overlap
            o=ov[j].copy(); o[pick]=-1; pick.append(int(o.argmax()))
        pick=sorted(pick,key=lambda i:th[i]); y=Y[:,pick]; Xo=y; tp=th[pick]; X=Vc@y.astype(C64); tau=0.5*(tp[nv-1]+tp[nv]); E=tp[nv-1:nv+1]/g.kn2; dE=np.abs(E-Eo).max(); Eo=E
        quiet=quiet+1 if dE<tol else 0
        if verbose: print('   it',it,'E',np.round(tp/g.kn2,6),'change %.1e'%dE)
        if quiet>=2 or it==itmax-1: break
        R=Ac@y.astype(C64)-X*tp.astype(np.float32); t=R/np.maximum(d[:,None]-tp,0.2*tp).astype(np.float32); t[ii]=fl.sla.lu_solve(lu,R[ii],check_finite=False)
        for _ in (0,1): t=t-Vc@dag(dag(t)@Vc)
        t=np.linalg.qr(t)[0]
    r=(tp/g.kn2,dE,it); return r+((g.m.copy(),X,tau),) if keep else r
