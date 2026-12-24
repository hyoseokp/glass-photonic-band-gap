# Separate photonic band program (plane waves, H field), written without use of the programs in bands/.
# Three discretisations of the map E = eps^-1 D in the truncated plane-wave space:
#   'hcs'    : inverse of the truncated Toeplitz matrix of eps            (Ho, Chan, Soukoulis)
#   'direct' : truncated Toeplitz matrix of 1/eps                         (Ritz values: upper bounds)
#   'fff'    : hcs for the tangential, direct for the normal part of D at the surface (fast factorisation)
import os
for _v in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ.setdefault(_v,"4")
import json, numpy as np, scipy.linalg as sla, scipy.fft as sfft
NT=int(os.environ["OMP_NUM_THREADS"])
A_BCC=0.5*np.array([[-1,1,1],[1,-1,1],[1,1,-1.]])
A_FCC=0.5*np.array([[0,1,1],[1,0,1],[1,1,0.]])

def plane_frac(L,d):
    """Volume fraction with L>0 of a voxel; L at its centre, d[i] change of L across the voxel along edge i."""
    a=np.abs(d); s=a.sum(0); f=(L>0).astype(np.float64); cut=np.abs(L)<0.5*s
    ac=a[:,cut]; ac=np.maximum(ac,1e-3*s[cut]); sc=ac.sum(0); ac=ac/sc; t=L[cut]/sc+0.5
    V=np.zeros_like(t)
    for i in (0,1):
        for j in (0,1):
            for k in (0,1): V+=(-1)**(i+j+k)*np.maximum(t-i*ac[0]-j*ac[1]-k*ac[2],0)**3
    f[cut]=np.clip(V/(6*ac.prod(0)),0,1)
    return f

def coef(field,M,mm,voxel_mean):
    """Fourier coefficients c_m, |m_i|<=mm, of a real field on the M^3 primitive grid; divide out the voxel average."""
    F=sfft.fftn(field,workers=NT)/M**3; r=np.arange(-mm,mm+1); F=F[np.ix_(r%M,r%M,r%M)]
    if voxel_mean:
        s=np.sinc(r/M); F=F/(s[:,None,None]*s[None,:,None]*s[None,None,:])
    return F

class Level:
    """Level function of a file in crystals/ on a M^3 grid of the primitive cell (point c -> r = c@A, unit: cubic period)."""
    def __init__(s,name):
        d=json.load(open(name,encoding='utf-8')); s.A={'bcc':A_BCC,'fcc':A_FCC,'sc':np.eye(3)}[d['lattice']]; s.eps=d['index']**2; s.n=d['bands_below_gap']; s.y0=d['y0']
        s.h=np.array(d['hkl']); s.c=np.array(d['re'])+1j*np.array(d['im']); s.m=np.rint(s.h@s.A.T).astype(int)
        assert abs(s.h@s.A.T-s.m).max()<1e-12
    def spec(s,M):
        C=np.zeros((M,M,M),complex); m=s.m%M; C[m[:,0],m[:,1],m[:,2]]+=s.c; m=(-s.m)%M; C[m[:,0],m[:,1],m[:,2]]+=np.conj(s.c); C[0,0,0]+=s.y0
        return C
    def grid(s,M,grad=True,mean=False):
        """mean=True: L averaged over the voxel, which removes the leading curvature bias of plane_frac."""
        C=s.spec(M)
        if mean: z=np.sinc(np.fft.fftfreq(M)); C*=z[:,None,None]*z[None,:,None]*z[None,None,:]
        L=(sfft.ifftn(C,workers=NT)*M**3).real
        if not grad: return L
        r=np.fft.fftfreq(M,1./M); g=[]
        for i in range(3):
            sh=[1,1,1]; sh[i]=M; g.append((sfft.ifftn(C*(2j*np.pi*r.reshape(sh)),workers=NT)*M**3).real)
        return L,np.array(g)   # dL/dc_i

def grid_c(M):
    x=np.arange(M)/M; return np.stack(np.meshgrid(x,x,x,indexing='ij'))

def channel_level(ch,M,cap='round'):
    """Signed distance to the nearest channel surface (negative inside a channel) and its gradient dc, on the primitive grid."""
    A=np.array(ch['A'],float); Ai=np.linalg.inv(A); best=np.full((M,M,M),9.); G=np.zeros((3,M,M,M))
    for hole in ch['holes']:
        for e in np.array(hole['ends'],float):
            mid=np.array(hole['c'])+0.5*(e@Ai); le=np.linalg.norm(e); w=(le/2+ch['radius']+0.05)*np.linalg.norm(Ai,axis=0); assert w.max()<0.5
            ix=[np.arange(int(np.ceil((mid[i]-w[i])*M)),int(np.floor((mid[i]+w[i])*M))+1) for i in range(3)]      # box around the channel
            dc=np.stack(np.meshgrid(*[ix[i]/M-mid[i] for i in range(3)],indexing='ij')); r=np.einsum('iabc,ij->jabc',dc,A)+0.5*e[:,None,None,None]   # from the hole centre
            t=np.einsum('jabc,j->abc',r,e)/le**2; tt=np.clip(t,0,1) if cap=='round' else t
            q=r-tt[None]*e[:,None,None,None]; dist=np.sqrt((q**2).sum(0))+1e-12; lev=dist-ch['radius']; gr=q/dist
            if cap=='flat': lev=np.maximum(lev,np.maximum(-t*le,(t-1)*le))
            sel=np.ix_(*[i%M for i in ix]); old=best[sel]; b=lev<old; best[sel]=np.where(b,lev,old)
            for a in range(3): o=G[a][sel]; G[a][sel]=np.where(b,gr[a],o)
    return best,G

class Crystal:
    """eps(r)=1+(R-1)f(r); Fourier coefficients of f and of the projector n n^T extended smoothly from the surface."""
    def __init__(s,name=None,M=256,mm=40,channels=None,d0=0.06,R=None,cap='round'):
        lv=Level(name); s.A=lv.A; s.R=lv.eps if R is None else R; s.n=lv.n
        L,g=lv.grid(M,mean=True); f=plane_frac(L,g/M); Ai=np.linalg.inv(s.A)
        gr=np.einsum('ai,ixyz->axyz',Ai,g)            # Cartesian gradient
        if channels is not None:
            l2,g2=channel_level(channels,M,cap); g2c=np.einsum('ia,axyz->ixyz',s.A,g2)   # change along primitive edges
            f2=plane_frac(l2,g2c/M); f=f*f2
            d1=L/np.sqrt((gr**2).sum(0)+1e-9); near=np.abs(l2)<np.abs(d1)
            near&=l2<2*channels['radius']
            gr=np.where(near[None],g2,gr); L=np.where(near,l2,L)
        s.finish(f,L,gr,M,mm,d0)
    def finish(s,f,L,gr,M,mm,d0):
        s.M=M; s.mm=mm; s.K=2*mm+1; s.fill=f.mean(); s.f=coef(f,M,mm,True).ravel(); s.G=2*np.pi*np.linalg.inv(s.A).T   # rows: reciprocal vectors
        den=(gr**2).sum(0)+(L/d0)**2+1e-12; s.N={}
        for a in range(3):
            for b in range(a,3): s.N[a,b]=coef(gr[a]*gr[b]/den,M,mm,False).ravel()
        s.V=abs(np.linalg.det(s.A))
        if hasattr(s,'n'): s.kn2=(3*np.pi**2*s.n/s.V)**(2/3)
    def waves(s,k,N=None,gmax=None):
        """The N plane waves with the smallest |k+G| (k Cartesian, units 1/a)."""
        r=int(np.ceil((max(N or 0,8)*3/(4*np.pi))**(1/3)*1.9))+2
        x=np.arange(-r,r+1); m=np.stack(np.meshgrid(x,x,x,indexing='ij'),-1).reshape(-1,3); q=k+m@s.G; q2=(q**2).sum(1)
        if gmax is not None: i=np.flatnonzero(q2<gmax**2); i=i[np.argsort(q2[i],kind='stable')]
        else: i=np.argsort(q2,kind='stable')[:N]
        assert abs(m[i]).max()<r and 2*abs(m[i]).max()<=s.mm, 'coefficient box too small'
        return m[i]
    def toep(s,flat,m,dtype):
        key=(m[:,0]*s.K+m[:,1])*s.K+m[:,2]; c0=(s.mm*s.K+s.mm)*s.K+s.mm
        return flat.astype(dtype)[key[:,None]-key[None,:]+c0]
    def eta(s,m,method,dtype=complex):
        I=np.eye(len(m),dtype=dtype)
        if method=='direct': return I+(1/s.R-1)*s.toep(s.f,m,dtype)
        e=I+(s.R-1)*s.toep(s.f,m,dtype); c=sla.cho_factor(e,lower=True,overwrite_a=True,check_finite=False)
        Q=sla.cho_solve(c,I,overwrite_b=True,check_finite=False); Q=0.5*(Q+Q.conj().T)
        if method=='hcs': return Q
        Del=np.eye(len(m),dtype=dtype)+(1/s.R-1)*s.toep(s.f,m,dtype)-Q; out={}
        for (a,b),c in s.N.items():
            S=Del@s.toep(c,m,dtype); S=0.5*(S+S.conj().T); out[a,b]=S+Q if a==b else S
        return out
    def ham(s,k,m,method,dtype=complex,eta=None):
        q=k+m@s.G; qn=np.linalg.norm(q,axis=1); qh=np.where(qn[:,None]>1e-9,q/np.maximum(qn,1e-9)[:,None],np.array([[0,0,1.]]))
        a=np.where(np.abs(qh[:,[2]])<0.9,np.array([[0,0,1.]]),np.array([[1.,0,0]])); u=np.cross(a,qh); u/=np.linalg.norm(u,axis=1)[:,None]; v=np.cross(qh,u)
        rd=np.float32 if dtype==np.complex64 else np.float64
        U=[(qn[:,None]*x).astype(rd) for x in (u,v)]; N=len(m)
        if eta is None: eta=s.eta(m,method,dtype)
        H=np.empty((2*N,2*N),dtype=dtype,order='F')
        for i in range(2):
            for j in range(2):
                if isinstance(eta,dict):
                    B=np.zeros((N,N),dtype=dtype)
                    for (a,b),X in eta.items():
                        W=np.outer(U[i][:,a],U[j][:,b])
                        if a!=b: W=W+np.outer(U[i][:,b],U[j][:,a])
                        B+=W*X
                else: B=(U[i]@U[j].T)*eta
                H[i*N:(i+1)*N,j*N:(j+1)*N]=B
        return H
    def bands(s,k,N,method='fff',lo=None,hi=None,dtype=complex,vectors=False,m=None,gmax=None):
        """Energies k0^2 (units 1/a^2) of the bands lo..hi (1-based)."""
        k=np.asarray(k,float); m=s.waves(k,N,gmax) if m is None else m
        H=s.ham(k,m,method,dtype); lo=1 if lo is None else lo; hi=2*len(m) if hi is None else hi
        r=sla.eigh(H,eigvals_only=not vectors,subset_by_index=[lo-1,hi-1],driver='evr',overwrite_a=True,check_finite=False)
        return (r[0],r[1],m) if vectors else r

class Spheres(Crystal):
    """Test crystals: spheres (radius r) at given basis points; solid outside (air spheres) or inside."""
    def __init__(s,A,basis,r,eps_in,eps_out,M=128,mm=30,d0=0.06):
        s.A=np.array(A); C=grid_c(M); best=np.full((M,M,M),9.); G=np.zeros((3,M,M,M))
        for b in basis:
            for sh in np.ndindex(5,5,5):
                dc=C-np.array(b)[:,None,None,None]+(np.array(sh)-2.)[:,None,None,None]; x=np.einsum('iabc,ij->jabc',dc,s.A)
                dist=np.sqrt((x**2).sum(0))+1e-12; w=dist-r<best; best=np.where(w,dist-r,best); G=np.where(w[None],x/dist,G)
        # f = fraction of the phase with eps=R relative to 1 (after scaling eps by eps_low)
        sg=1. if eps_out>eps_in else -1.; s.scale=min(eps_in,eps_out); s.R=max(eps_in,eps_out)/s.scale
        gc=np.einsum('ia,axyz->ixyz',s.A,G); f=plane_frac(sg*best,sg*gc/M); s.finish(f,best,G,M,mm,d0)
