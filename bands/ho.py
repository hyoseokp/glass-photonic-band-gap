"""Complete 3D gaps for light in two-material crystals without point symmetry. H-field plane waves, permittivity matrix inverted in the basis (Ho, Chan and Soukoulis), waves far from the gap eliminated exactly (Schur complement at the gap energy).
eps(r) = R where g(r) + y0 > 0 and 1 elsewhere, g = sum over +-G pairs, |G| < gm 2 k_n, rms 1. The interface is smoothed over .35 voxel along its normal and the Fourier coefficients are corrected for it, so the structure is two-valued and still has exact gradients. Units: primitive cell of volume 1, k_n = (3n/8 pi)^(1/3) = 1 after scaling, n = bands below the gap (both polarisations).
Continuation: the ratio R goes down while the gap stays open; the k-points are the band extrema over the whole zone, refined with group velocities, and are renewed in every step."""
import os,sys,json,time,numpy as np,torch
from scipy import fft as sf
BASIS={'sc':np.eye(3),'bcc':(1-np.eye(3))/2**(1/3),'fcc':(1-2*np.eye(3))/4**(1/3)}
SH=float(os.environ.get('SHEAR') or 0)/100                                                 # change of the length along (111), in %, at constant volume (rhombohedral lattice); keeps the threefold axis (group R)
def stretch(h):n=np.ones((3,3))/3;return (np.eye(3)-n)*(1+h)**.5+n/(1+h)                   # acts on reciprocal vectors
BASIS={k:v@stretch(SH) for k,v in BASIS.items()}
class Sym:
    """space group with the rotations of the group T or a subgroup. sg: T = 23, T1 = 2_1 3 (screw axes), R = the threefold axis alone, D = 222, D1 = 2_1 2_1 2_1; off for 1"""
    def __init__(s,C,sg):
        a=C.kn*dict(sc=1,bcc=2**(1/3),fcc=4**(1/3))[C.lat];I=np.eye(3);D=[(np.diag(d),np.array(t)*a/2 if '1' in sg else np.zeros(3)) for d,t in (((1,1,1),(0,0,0)),((-1,-1,1),(1,0,1)),((-1,1,-1),(0,1,1)),((1,-1,-1),(1,1,0)))]
        Z=np.roll(I,1,0);s.ops=[(np.linalg.matrix_power(Z,k)@m,np.linalg.matrix_power(Z,k)@t) for k in range(3 if sg[0] in 'TR' else 1) for m,t in (D if sg[0] in 'TD' else D[:1])];s.P,s.b,s.ib=C.P,C.b,np.linalg.inv(C.b);T={}
        for i,v in enumerate(C.G):T[tuple(v)]=(i,1);T[tuple(-v)]=(i,-1)
        s.m=[]
        for R,t in s.ops:                                                                    # a(G) = a(R^T G) exp(-2 pi i G.t)
            h=np.rint((C.G@C.b)@R@s.ib).astype(int);j=[T[tuple(v)] for v in h];s.m.append((np.array([v[0] for v in j]),np.array([v[1] for v in j]),np.exp(-2j*np.pi*((C.G@C.b)@t))))
    def proj(s,v):
        a=v[:s.P]-1j*v[s.P:];o=0
        for j,g,f in s.m:x=a[j];o=o+np.where(g>0,x,x.conj())*f
        o=o/len(s.m);return np.r_[o.real,-o.imag]
    def basis(s):
        """orthonormal basis (columns) of the amplitudes that keep the symmetry"""
        n=2*s.P;o=[];seen=np.zeros(s.P,bool)
        for i in range(s.P):
            if seen[i]:continue
            for q in {int(np.where(j==i)[0][0]) for j,_,_ in s.m}|{int(j[i]) for j,_,_ in s.m}:seen[q]=True
            V=[]
            for a in (i,i+s.P):
                e=np.zeros(n);e[a]=1;v=s.proj(e)
                for u in V:v=v-u*(u@v)
                l=np.linalg.norm(v)
                if l>1e-6:V.append(v/l)
            o+=V
        return np.array(o).T
    def irr(s,K):
        """one representative of every star of k"""
        q=K@s.b;c=np.stack([g*(q@R.T)@s.ib for R,_ in s.ops for g in (1,-1)],1);c=c-np.floor(c+.5-1e-7);key=(c.round(5)@np.array([1,1.37e2,1.9e4]));return c[np.arange(len(K)),key.argmax(1)]
CHAN=json.load(open(os.environ['CHAN'])) if os.environ.get('CHAN') else None
def chdist(x):
    """signed distances in cubic periods at the points x (primitive coordinates): outside the channels > 0, inside the filled balls > 0"""
    A=torch.tensor(CHAN['A'],device=x.device,dtype=x.dtype);o=torch.full((len(x),),9.,device=x.device,dtype=x.dtype);f=-o.clone()
    for h in CHAN['holes']:
        c=torch.tensor(h['c'],device=x.device,dtype=x.dtype);r=((x-c+.5)%1-.5)@A
        for e in h['ends']:
            v=torch.tensor(e,device=x.device,dtype=x.dtype);u=((r@v)/(v@v)).clamp(0,1);o=torch.minimum(o,(r-u[:,None]*v).norm(dim=1)-CHAN['radius'])
    for h in CHAN['balls']:
        c=torch.tensor(h['c'],device=x.device,dtype=x.dtype);f=torch.maximum(f,h['r']-(((x-c+.5)%1-.5)@A).norm(dim=1))
    return o,f
class Crystal:
    def __init__(s,lat,n,mode='P1',cq=2.,gm=1.06,pw=(.62,1.42),M=0,dev='cuda',single=True,pol=2):
        """mode P1 = free phases, P-1 = inversion centre (real matrices); cq = cut-off in k_n; pw = waves kept, the others are eliminated; pol = 1 is the scalar wave in the same structure with half as many bands (fast source of starting designs)"""
        s.lat,s.n,s.mode,s.dev,s.p=lat,n,mode,dev,pol;s.nn=n*pol//2;s.kn=(3*n/8/np.pi)**(1/3);s.b=BASIS[lat]/s.kn;s.real=mode=='P-1';s.f=torch.float32 if single else torch.float64;s.c=s.f if s.real else (torch.complex64 if single else torch.complex128)
        s.Nw=int(round(cq**3*n/2));s.pa,s.pb=int(round(pw[0]**3*n/2)),min(int(round(pw[1]**3*n/2)),s.Nw);al=np.linalg.norm(np.linalg.inv(s.b).T,axis=1).max();m=int(np.ceil(max(cq+1.2,2*gm)*al));r=np.arange(-m,m+1);g=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);q=np.linalg.norm(g@s.b,axis=1)
        s.gall=torch.as_tensor(g[q<cq+1.2],device=dev);s.M=M or sf.next_fast_len(int(np.ceil(8.6*cq*al)));s.B=torch.as_tensor(s.b,device=dev,dtype=torch.float64)
        k=(q>1e-9)&(q<=2*gm);G=g[k];G=G[np.lexsort((G[:,2],G[:,1],G[:,0],q[k].round(9)))];keep=[i for i,v in enumerate(G) if tuple(v)>tuple(-v)];s.G=G[keep];s.gq=np.linalg.norm(s.G@s.b,axis=1);s.P=len(s.G);s.np=1+s.P*(1 if s.real else 2);S=np.array([s.M**2,s.M,1]);s.ip=torch.as_tensor((s.G%s.M)@S,device=dev);s.im=torch.as_tensor(((-s.G)%s.M)@S,device=dev);s.S=torch.as_tensor(S,device=dev);s.w=.35*s.kn/s.M
        r=np.rint(np.fft.fftfreq(s.M)*s.M).astype(int);q=(np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)@s.b);q=(q**2).sum(1);s.sym=None;s.D=torch.as_tensor(np.where(q<(2*cq+.6)**2,np.exp(.5*(2*np.pi*s.w)**2*q),0.),device=dev)
    def level(s,y):
        """g + y0 and |grad g| on the grid (y torch, differentiable)"""
        v=y[1:]/y[1:].norm();a=(v[:s.P].to(torch.complex128) if s.real else torch.complex(v[:s.P],-v[s.P:]))/2**.5;q=torch.as_tensor(s.G@s.b,device=s.dev)*2j*np.pi;f=torch.stack([a]+[a*q[:,i] for i in range(3)]);z=torch.zeros(4,s.M**3,dtype=torch.complex128,device=s.dev).index_add(1,s.ip,f).index_add(1,s.im,f.conj());z=torch.fft.ifftn(z.view(4,s.M,s.M,s.M),dim=(1,2,3),norm='forward').real;return s.cut(z[0]+y[0],((z[1:]**2).sum(0)+.1).sqrt())
    def cut(s,p,g):
        """round channels taken out of the solid and small balls filled (file CHAN, crystals/search_format/channels_*.json)"""
        if not CHAN:return p,g
        if getattr(s,'_ch',None) is None:
            r=torch.arange(s.M,device=s.dev,dtype=torch.float64)/s.M;x=torch.stack(torch.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);q=float((torch.as_tensor(s.b,dtype=torch.float64)@torch.tensor(CHAN['A'],dtype=torch.float64).T)[0,0]);s._ch=[v.view(s.M,s.M,s.M)/q for v in chdist(x)]
        o,f=s._ch;return torch.minimum(torch.maximum(p,g*f),g*o),g
    def theta(s,y):
        p,g=s.level(y);return .5*(1+torch.erf(p/g/(2**.5*s.w)))
    def eps(s,y,R):return 1+(R-1)*s.theta(y)
    def waves(s,k):
        """k (nk,3) in primitive reciprocal coordinates: the Nw smallest |k+G|, eliminated ones last"""
        q=(k[:,None]+s.gall)@s.B;e=(q**2).sum(-1);e,i=e.sort(dim=1,stable=True);i=i[:,:s.Nw];i=torch.cat([i[:,s.pa:s.pb],i[:,:s.pa],i[:,s.pb:]],1);g=s.gall[i];return g,(k[:,None]+g)@s.B
    def basis(s,q):
        """transverse unit vectors e1, e2 and the curls q x e (nk,3,2 Nw)"""
        l=q.norm(dim=-1,keepdim=True);u=torch.where(l>1e-7,q/l.clamp_min(1e-9),torch.tensor([0.,0.,1.],device=s.dev,dtype=q.dtype))
        if s.p==1:return u.mT.to(s.f),torch.cat([l,0*l,0*l],-1).mT.to(s.f)
        t=torch.zeros_like(u).scatter_(-1,u.abs().argmin(-1,keepdim=True),1.);e1=torch.linalg.cross(u,t);e1=e1/e1.norm(dim=-1,keepdim=True);e2=torch.linalg.cross(u,e1);h=torch.stack([e1,e2],2);c=torch.stack([l*e2,-l*e1],2);f=lambda v:v.reshape(len(q),-1,3).mT.to(s.f);return f(h),f(c)
    def solve(s,eh,ks,E0,nb,vec=True,dk=False,full=False):
        """nb levels on each side of the gap at the k-points. eh = Fourier transform of eps. Returns energies (nk,2nb), electric amplitudes (nk,2nb,3,Nw), indices, gradient with respect to k (cartesian, of the two edge bands)"""
        g,q=s.waves(ks);h,U=s.basis(q);nk,N=len(ks),s.Nw;ix=(((g[:,:,None]-g[:,None])%s.M)*s.S).sum(-1);A=torch.cholesky_inverse(torch.linalg.cholesky(eh[ix]));del ix;P=s.p;ex=lambda a:a.repeat_interleave(P,1).repeat_interleave(P,2) if P>1 else a;p=P*(s.pb-s.pa);j=torch.arange(s.nn-nb,s.nn+nb,device=s.dev)
        H=(U.mT@U)*ex(A)
        if full or P*N<720:w,v=torch.linalg.eigh(H);w=w[:,s.nn-nb:s.nn+nb];v=v[:,:,s.nn-nb:s.nn+nb]
        else:
            V=H[:,p:,:p];F=torch.eye(P*N-p,dtype=H.dtype,device=s.dev)*E0-H[:,p:,p:];X=torch.linalg.solve(F,V) if s.dev!='cpu' else torch.stack([torch.linalg.solve(a,b) for a,b in zip(F,V)]);del F;K=H[:,:p,:p]+V.mH@X;w,v=torch.linalg.eigh((K+K.mH)/2);j=j-P*s.pa;w,v=w[:,j],v[:,:,j];o=X@v;nr=1+(o.abs()**2).sum(1);w=E0+(w-E0)/nr;v=torch.cat([v,o],1)/nr[:,None]**.5;del X,V,K
        if not vec:return w
        c=(U[:,None]*v.mT[:,:,None]).view(nk,2*nb,3,N,P).sum(-1);d=torch.einsum('kij,kbcj->kbci',A,c);r=[w,d,g]
        if dk and P==1:r.append(2*((h[:,None]*v.mT[:,nb-1:nb+1,None]).conj()*d[:,nb-1:nb+1,:1]).sum(-1).real)
        elif dk:hh=(h[:,None]*v.mT[:,nb-1:nb+1,None]).view(nk,2,3,N,2).sum(-1);z=d[:,nb-1:nb+1];r.append(2*torch.stack([(z[:,:,(a+1)%3]*hh[:,:,(a+2)%3].conj()*-1+z[:,:,(a+2)%3]*hh[:,:,(a+1)%3].conj()).sum(-1).real for a in range(3)],-1))
        return r
    def chunk(s):
        z=2 if s.c in (torch.complex64,torch.float64) else 4 if s.c==torch.complex128 else 1;m=float(os.environ.get('MEM','0')) or (torch.cuda.get_device_properties(0).total_memory*(.5 if torch.cuda.get_device_properties(0).total_memory>5e10 else .15) if s.dev!='cpu' else 2e9);return max(1,min(256,int(m/(4*z*(s.p*s.Nw)**2*3.2))))
    def eh(s,y,R):
        with torch.no_grad():h=torch.fft.fftn(s.eps(torch.as_tensor(y,device=s.dev,dtype=torch.float64),R),norm='forward').reshape(-1)*s.D
        return (h.real if s.real else h).to(s.c)
    def fill(s,y):
        with torch.no_grad():return float(s.theta(torch.as_tensor(y,device=s.dev,dtype=torch.float64)).mean())
    def bands(s,eh,ks,E0,nb=1,dk=False,full=False):
        ks=torch.as_tensor(ks,device=s.dev,dtype=torch.float64);w,v=[],[]
        for q in ks.split(s.chunk()):
            r=s.solve(eh,q,E0,nb,vec=dk,dk=dk,full=full)
            if dk:w.append(r[0]);v.append(r[3])
            else:w.append(r)
        w=torch.cat(w).double().cpu().numpy();return (w,torch.cat(v).double().cpu().numpy()) if dk else w
    def grad(s,y,R,ks,E0,T,nb):
        """soft gap (relative, in energy) and its gradient with respect to y"""
        eh=s.eh(y,R);ks=torch.as_tensor(ks,device=s.dev,dtype=torch.float64);parts=ks.split(s.chunk())
        keep=[s.solve(eh,q,E0,nb) for q in parts];w=torch.cat([k[0] for k in keep]).double()
        L,H=w[:,:nb],w[:,nb:];l,u=L.max(),H.min();pl=torch.softmax(((L-l)/T).reshape(-1),0).view_as(L);pu=torch.softmax((-(H-u)/T).reshape(-1),0).view_as(H);a=float(l+T*torch.logsumexp(((L-l)/T).reshape(-1),0));b=float(u-T*torch.logsumexp((-(H-u)/T).reshape(-1),0));S=a+b
        wt=torch.cat([pl*(-2/S-2*(b-a)/S**2),pu*(2/S-2*(b-a)/S**2)],1);tot=torch.zeros(s.M,s.M,s.M,dtype=torch.float64,device=s.dev);z=0
        for q,kp in zip(parts,keep):
            o=wt[z:z+len(q)];z+=len(q);act=(o.abs()>1e-5*wt.abs().max()).any(1)
            if not act.any():continue
            d,g=kp[1][act],kp[2][act]
            o=o[act];ix=((g%s.M)*s.S).sum(-1);ki,bi=(o.abs()>1e-5*wt.abs().max()).nonzero(as_tuple=True)
            for c in range(0,len(ki),48):
                i,b_=ki[c:c+48],bi[c:c+48];Z=torch.zeros(len(i),3,s.M**3,dtype=torch.complex64,device=s.dev);Z.scatter_(2,ix[i][:,None].expand(-1,3,-1),d[i,b_].to(torch.complex64));tot-=((torch.fft.ifftn(Z.view(-1,3,s.M,s.M,s.M),dim=(2,3,4),norm='forward').abs()**2).sum(1).double()*o[i,b_][:,None,None,None]).sum(0)
        tot=torch.fft.ifftn(torch.fft.fftn(tot)*s.D.view(s.M,s.M,s.M)).real/s.M**3
        with torch.enable_grad():v=torch.tensor(y,device=s.dev,dtype=torch.float64,requires_grad=True);g0=torch.autograd.grad((s.eps(v,R)*tot).sum(),v)[0]
        return 2*(b-a)/S,g0.cpu().numpy(),float(2*(u-l)/(u+l)),float(l+u)/2
    def mesh(s,NKs,rnd=0,seed=0):
        """Gamma-centred grids, half of the zone, and random points"""
        o=[]
        for NK in np.atleast_1d(NKs):
            r=(np.arange(NK)-(NK-1)//2)/NK;k=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)
            if s.sym:o+=list(s.sym.irr(k));continue
            m=k-np.floor(k+.5-1e-9);j=-k;j=j-np.ceil(j-.5-1e-9);o+=[a for a,c in zip(k,j) if tuple(a.round(6))>=tuple(c.round(6))]
        o=np.array(o)
        if rnd:o=np.vstack([o,np.random.default_rng(seed).random((rnd,3))-.5])
        return o[np.sort(np.unique(o.round(6),axis=0,return_index=True)[1])]
def near(a,b):d=a-b;d=d-np.round(d);e=a+b;e=e-np.round(e);return np.minimum(np.abs(d).max(-1),np.abs(e).max(-1))
def edges(C,y,R,NK,E0,m=8,it=9,rnd=200,seed=0,old=None,raw=4,shift=False):
    """true band edges over the whole zone: grids, random points and the working set, then ascent with group velocities. Returns gap, mid energy, extremal and worst raw k-points"""
    eh=C.eh(y,R);K=C.mesh(NK,rnd,seed);h0=1/np.max(NK)
    if shift:K=K+(np.random.default_rng(seed).random(3)-.5)*h0
    if old is not None:K=np.vstack([K,old])
    if C.sym:K=C.sym.irr(K);K=K[np.sort(np.unique(K.round(5),axis=0,return_index=True)[1])]
    for _ in range(3):
        w=C.bands(eh,K,E0);l,u=w[:,0].max(),w[:,1].min();e=(l+u)/2;ok=abs(e-E0)<.006*E0;E0=e
        if ok:break
    P=[];sd=[];W=[]
    for b,sg in ((0,1),(1,-1)):
        p=[];o=np.argsort(-sg*w[:,b]);W+=list(K[o[:raw]])
        for i in o:
            if not p or near(K[i],np.array(p)).min()>.7*h0:p.append(K[i])
            if len(p)==m:break
        P+=p;sd+=[b]*len(p)
    P,sd=np.array(P),np.array(sd);sg=1-2*sd;r=np.arange(len(P));w,g=C.bands(eh,P,E0,1,True);v=sg*w[r,sd];g=(sg[:,None]*g[r,sd]);h=np.full(len(P),.25*h0)*np.linalg.norm(C.b,axis=1).mean();ib=np.linalg.inv(C.b)
    for _ in range(it):
        Q=P+(h/np.linalg.norm(g,axis=1).clip(1e-12))[:,None]*g@ib;w,g2=C.bands(eh,Q,E0,1,True);v2=sg*w[r,sd];up=v2>v;P[up],v[up],g[up]=Q[up],v2[up],(sg[:,None]*g2[r,sd])[up];h=np.where(up,1.5*h,.35*h)
    l,u=v[sd==0].max(),-v[sd==1].max();C.ext=[(C.sym.irr(P) if C.sym else P)[sd==b][np.argsort(-v[sd==b])] for b in (0,1)];K=np.vstack([P,np.array(W)]);return 2*(u-l)/(u+l),(u+l)/2,C.sym.irr(K) if C.sym else K      # C.ext: extrema of either edge, worst first
class Opt:
    """L-BFGS ascent of the soft gap with a limited step. The memory survives changes of the k-set; only k-points whose bands come near the edges are recomputed in every step"""
    def __init__(s,C,nb,mem=25,smax=.08):s.C,s.nb,s.m,s.smax=C,min(nb,C.nn),mem,smax;s.S=[];s.Y=[]
    def near(s,y,R,K,E,T):
        w=s.C.bands(s.C.eh(y,R),K,E);l,u=w[:,0].max(),w[:,1].min();d=np.minimum(l-w[:,0],w[:,1]-u)/E;o=np.argsort(d);k=max(6 if s.C.sym else 24,int((d<4.5*T).sum()));return K[np.sort(o[:k])],2*(u-l)/(u+l),(u+l)/2
    def f(s,y,R,K,E,T):
        a,g,gt,e=s.C.grad(y,R,K,E,T*E,s.nb)
        if s.C.sym:g[1:]=s.C.sym.proj(g[1:])
        n=np.linalg.norm(y[1:]);g[1:]-=y[1:]*(y[1:]@g[1:])/n**2;return -a,-g,gt,min(1.05*E,max(.95*E,e))
    def go(s,y,R,K,E,T,it,every=10):
        y=y.copy();y[1:]/=np.linalg.norm(y[1:]);A,gt,E=s.near(y,R,K,E,T);v,g,_,E=s.f(y,R,A,E,T);nf=1;best=(gt,y,E)
        for i in range(it):
            if i and i%every==0:                                                             # look at the whole set again
                A,gt,E=s.near(y,R,K,E,T);v,g,_,E=s.f(y,R,A,E,T)
                if gt>best[0]:best=(gt,y,E)
            q=g.copy();al=[]
            for S,Y in zip(s.S[::-1],s.Y[::-1]):a=S@q/(S@Y);al.append(a);q-=a*Y
            if s.S:q*=s.S[-1]@s.Y[-1]/(s.Y[-1]@s.Y[-1])
            else:q*=.02/np.linalg.norm(q)
            for (S,Y),a in zip(zip(s.S,s.Y),al[::-1]):q+=(a-Y@q/(S@Y))*S
            if q@g<=0:q=g*.02/np.linalg.norm(g);s.S=[];s.Y=[]
            q*=min(1,s.smax/np.linalg.norm(q));t=1.;ok=False
            for _ in range(6):
                y2=y-t*q;v2,g2,_,E2=s.f(y2,R,A,E,T);nf+=1
                if v2<v-1e-4*t*(q@g):ok=True;break
                t*=.35
            if not ok:s.S=[];s.Y=[];continue
            S,Y=y2-y,g2-g
            if S@Y>1e-10*np.linalg.norm(S)*np.linalg.norm(Y):s.S.append(S);s.Y.append(Y);s.S=s.S[-s.m:];s.Y=s.Y[-s.m:]
            n=np.linalg.norm(y2[1:]);y,v,g,E=y2,v2,g2,E2
            if abs(n-1)>.3:y=y.copy();y[1:]/=n;g[1:]*=n;s.S=[];s.Y=[]
        A,gt,E=s.near(y,R,K,E,T)
        if gt>best[0]:best=(gt,y,E)
        y=best[1].copy();n=np.linalg.norm(y[1:]);y[1:]/=n;return best[0],y,best[2],nf
def run(C,Y,R00,NK,OUT,END,tag,step=.97,Rmin=1.2,its=40,T=(.006,.0025),log=print,km=900,goal=.002,kick=.2,rounds=5,part=.35,nb=3):
    if C.sym:km=km//6
    """rounds at the first ratio for every start, the best one goes on with falling ratio, then perturbed restarts from the best design"""
    t0=time.time();rng=np.random.default_rng(int.from_bytes(tag.encode(),'little')%2**32);best=None;cnt=[0]
    def clean(K):return K[np.sort(np.unique((K-np.round(K)).round(4),axis=0,return_index=True)[1])]
    def rnd(O,y,R,K,E,Tr,it=its):
        """one round: optimise on the working set, then search the whole zone and enlarge the set"""
        gw,y,E,nf=O.go(y,R,K,E,Tr,it);cnt[0]+=1;g,E,P=edges(C,y,R,NK,E,old=K,seed=cnt[0],shift=cnt[0]%3>0,**(dict(m=5,raw=4,rnd=24,it=6) if C.sym else dict(m=12,raw=8)));K=clean(np.vstack([P,K]))
        if len(K)>km:w=C.bands(C.eh(y,R),K,E);m=np.minimum(w[:,0].max()-w[:,0],w[:,1]-w[:,1].min());K=K[np.sort(np.argsort(m)[:km])]
        return g,y,E,K,gw
    def save(y,R,g,E,K):open(OUT,'a').write(json.dumps(dict(tag=tag,lat=C.lat,n=C.n,mode=C.mode,sg=os.environ.get('SG',''),R=R,index=R**.5,g=g,E=E,fill=C.fill(y),nk=len(K),t=time.time()-t0,y=[round(float(v),6) for v in y],k=K[:60].round(5).tolist()))+'\n')
    S=[]
    for q,y in enumerate(Y):
        if q and time.time()>t0+part*(END-t0):break
        O=Opt(C,nb);R0=R00
        if isinstance(y,tuple):y,R0,K0=y
        else:K0=None
        y=y.copy();y[1:]=C.sym.proj(y[1:]) if C.sym else y[1:];y[1:]/=np.linalg.norm(y[1:]);K=C.mesh(4) if K0 is None else np.vstack([C.mesh(4),K0]);E=float(C.bands(C.eh(y,R0),K[:6],.5,1,full=True).mean());g0=float('nan');o=[]
        for r in range(rounds):
            g,y,E,K,gw=rnd(O,y,R0,K,E,T[0]);o.append((g,gw))
            if r>=2 and g<-.02*max(1,136/C.n)**(2/3) or S and r>=3 and g<S[0][7]-.01:break
        S.append((g/(R0-1)**2,q,y,E,K,O,R0,g));S.sort(key=lambda v:-v[0]);log(f'{tag} start {q} R {R0} gaps (on the set) '+' '.join(f'{100*a:+.2f}({100*b:+.2f})' for a,b in o)+f' % (energy) fill {C.fill(y):.2f} k {len(K)} {time.time()-t0:.0f}s',flush=True);save(y,R0,g,E,K)
        if g>.02 and K0 is None:break
    _,q,y,E,K,O,R,g=S[0];fails=0
    while time.time()<END:
        if g>goal:
            if best is None or R<best[0]:best=(R,y.copy(),g,E,K)
            fails=0;lo=1+(R-1)*.8;hi=R                                                      # lowest ratio at which this design keeps a gap on the working set
            for _ in range(5):
                m=(lo+hi)/2;w=C.bands(C.eh(y,m),K,E*(1+.5*C.fill(y)*(R-m)/(1+C.fill(y)*(R-1))));l,u=w[:,0].max(),w[:,1].min()
                if u-l>goal*u:hi=m
                else:lo=m
            R=max(Rmin,1+(hi-1)*step)
        else:
            fails+=1
            if best is None and fails%3==0:R=1+(R-1)*1.15
            elif best is not None and fails>=4:                                               # restart: best design, perturbed
                z=rng.standard_normal(C.np-1)*(np.abs(best[1][1:])+.5/C.np**.5);y=best[1].copy();z=C.sym.proj(z) if C.sym else z;y[1:]+=kick*rng.random()*z/np.linalg.norm(z);R=1+(best[0]-1)*(1+.05*rng.random());E,K=best[3],best[4];O=Opt(C,nb);fails=0;log(f'{tag} restart from R {best[0]:.4f} (index {best[0]**.5:.4f})',flush=True)
        g,y,E,K,gw=rnd(O,y,R,K,E,T[1] if best else T[0]);log(f'{tag} R {R:.4f} index {R**.5:.4f} gap {100*g:+.3f} % (energy), on the set {100*gw:+.3f} fill {C.fill(y):.3f} k {len(K)} {time.time()-t0:.0f}s',flush=True);save(y,R,g,E,K)
    if g>goal and (best is None or R<best[0]):best=(R,y,g,E,K)
    log(f'RESULT {tag} n {C.n} smallest ratio with an open gap {best[0] if best else None} index {best[0]**.5 if best else None} gap {100*best[2] if best else None} %',flush=True);return best
def scalar(S,Y,NK,R0,END,tag,keep=6,its=30,stages=((1,2),(.6,2))):
    """best designs of the scalar wave: every start is optimised at falling ratio, sorted by gap / contrast^2"""
    t0=time.time();o=[]
    for q,y in enumerate(Y):
        if q and time.time()>END:break
        y=y.copy();y[1:]=S.sym.proj(y[1:]) if S.sym else y[1:];y[1:]/=np.linalg.norm(y[1:]);O=Opt(S,3);K=S.mesh(4);E=float(S.bands(S.eh(y,R0),K[:6],.5,1,full=True).mean());h=[]
        for f,n in stages:
            R=1+(R0-1)*f
            for r in range(n):gw,y,E,_=O.go(y,R,K,E,.006,its);g,E,P=edges(S,y,R,NK,E,old=K,seed=r+1,shift=True,**(dict(m=4,rnd=12,it=6) if S.sym else dict(m=8,rnd=60)));K=np.unique(np.vstack([P-np.round(P),K]).round(4),axis=0);h.append(g)
        o.append((h[-1],y));print(f'{tag} scalar start {q}: gaps '+' '.join(f'{100*v:+.2f}' for v in h)+f' % (energy) at ratio {R:.2f}, fill {S.fill(y):.2f}, k {len(K)}, {time.time()-t0:.0f}s',flush=True)
    o.sort(key=lambda v:-v[0]);return [y for g,y in o[:keep]]
def ico(C,pqr,noise,rng,phases=False,t=-.35):
    """icosidodecahedron on the Bragg sphere: {2q00} and cyclic {pqr} of the cubic (bcc) reciprocal lattice"""
    p,q,r=pqr;c=np.rint(C.G@(1-np.eye(3))).astype(int);y=np.zeros(C.np);y[0]=t;o=(p,q,r)
    for i,v in enumerate(np.abs(c)):
        if tuple(sorted(v))==(0,0,2*q) or any(tuple(v)==tuple(np.roll(o,j)) for j in range(3)):
            if C.real or not phases:y[1+i]=rng.choice([-1.,1.])
            else:f=2*np.pi*rng.random();y[1+i],y[1+C.P+i]=np.cos(f),np.sin(f)
    y[1:]/=np.linalg.norm(y[1:]);z=rng.standard_normal(C.np-1)*np.exp(-.5*((np.resize(C.gq,C.np-1)/2-.97)/.12)**2);y[1:]+=noise*z/np.linalg.norm(z);return y
def B6(a,b):return np.array([[a,b,0],[-a,b,0],[0,a,b],[0,-a,b],[b,0,a],[b,0,-a]],float).T
def lift(C,y,D,s,t,m=4):
    """design y of the icosahedral approximant s = p,q,r on crystal C -> crystal D, approximant t (both bcc): every Fourier vector gets its six-dimensional index with the smallest perpendicular part, amplitudes and phases are kept"""
    cub=lambda K:np.rint(K.G@(1-np.eye(3))).astype(int);c=cub(C);r=np.arange(-m,m+1);n=np.stack(np.meshgrid(*[r]*6,indexing='ij'),-1).reshape(-1,6);n=n[n.sum(1)%2==0];g=(n@B6(s[2],s[1]).T).round().astype(int);k=(g**2).sum(1)<=(c**2).sum(1).max()+.1;n,g=n[k],g[k];p=((n@B6(1,-2/(1+5**.5)).T)**2).sum(1);I={tuple(g[i]):(n[i],p[i]) for i in np.argsort(-p)}
    T={tuple(v):(i,1) for i,v in enumerate(cub(D))};T.update({tuple(-v):(i,-1) for i,v in enumerate(cub(D))});a=y[1:1+C.P]+(0 if C.real else 1j*y[1+C.P:]);best=None
    for sw in ([0,1,2],[1,0,2]):
        z=np.zeros(D.P,complex);w=lost=0.
        for v,x in zip(c[:,sw],a):
            q=I.get(tuple(v));u=None if q is None else T.get(tuple((B6(t[2],t[1])@q[0]).round().astype(int)[sw]));w+=abs(x)**2*(9. if q is None else q[1])
            if u is None:lost+=abs(x)**2
            else:z[u[0]]+=x if u[1]>0 else np.conj(x)
        if best is None or w<best[0]:best=(w,z,lost)
    w,z,lost=best;print(f'lift: mean perpendicular part {w/(abs(a)**2).sum():.3f}, weight lost {lost/(abs(a)**2).sum():.3f}',flush=True);o=np.r_[y[0],z.real] if D.real else np.r_[y[0],z.real,z.imag];o[1:]/=np.linalg.norm(o[1:]);return o
if __name__=='__main__':
    a=sys.argv;OUT,MIN,lat,n,mode,seed,start,R=a[1],float(a[2]),a[3],int(a[4]),a[5],int(a[6]),a[7],float(a[8]);END=time.time()+60*MIN;env=os.environ.get;dev=env('DEV','cuda');torch.set_num_threads(int(env('NT','8')));torch.backends.cuda.matmul.allow_tf32=False;torch.set_grad_enabled(False)
    C=Crystal(lat,n,mode,cq=float(env('CQ','2' if n>60 else '2.2' if n>20 else '2.8' if n>4 else '4.5')),gm=float(env('GM',str(1.06 if n>60 else 1.25 if n>20 else 1.6))),dev=dev);SG=env('SG','');C.sym=Sym(C,SG) if SG else None;NK=[int(v) for v in env('NK','8,12' if n<200 else '4,7').split(',')];rng=np.random.default_rng(seed);Y=[]
    if start.startswith('file'):                                                              # file:PATTERN, best designs of earlier runs on the same crystal, a few per cent above their ratio
        import glob
        for f in sorted(glob.glob(start.split(':')[1])):
            L=[json.loads(l) for l in open(f)];L=[l for l in L if l['n']==n and l['mode']==mode and l['g']>.0015]
            if L:Y.append(min(L,key=lambda l:l['R']))
        Y.sort(key=lambda l:l['R']);Y=[(np.array(l['y']),1+(l['R']-1)*1.01,np.array(l['k']) if 'k' in l else None) for l in Y[seed::int(env('OF','1'))]]
    if start.startswith('lift'):                                                              # lift:PATTERN:n:p,q,r:P,Q,R, best designs of a smaller approximant, one per file
        import glob;_,pat,n1,s,t=start.split(':');q=[]
        for f in sorted(glob.glob(pat)):
            L=[json.loads(l) for l in open(f)];L=[l for l in L if l['n']==int(n1) and l['g']>.001]
            if L:q.append(min(L,key=lambda l:l['R']))
        q.sort(key=lambda l:l['R']);C1={}
        for l in q[seed::int(env('OF','4'))]:
            if l['mode'] not in C1:C1[l['mode']]=Crystal(l['lat'],l['n'],l['mode'],cq=1.,dev='cpu')
            y=lift(C1[l['mode']],np.array(l['y']),C,*[tuple(map(int,v.split(','))) for v in (s,t)]);print('from',l['tag'],'index',l['index'],'gap',l['g'],flush=True);Y.append(y)
    sc=start.startswith('sc-');start=start[3*sc:]                                             # sc-TYPE: starts of this type go through the scalar wave first
    for q in range(0 if Y else int(env('NS','40' if sc else '12'))):
        if start.startswith('ico'):y=ico(C,tuple(map(int,start[3:].split(','))),(.05,.15,.3)[seed%3],rng,phases=seed%2==1)
        else:                                                                                 # all waves near the Bragg sphere: random phases (rand) or equal amplitudes with random signs (shell)
            m=C.gq/2
            if start=='even':                                                                 # shell whose amplitudes cover all directions evenly
                g=C.G@C.b/C.gq[:,None];w=((m>.93)&(m<1.03))*1.;D=np.exp(-(1-np.abs(g@g.T))/.03)
                for _ in range(200):w=w/(D@w).clip(1e-9)
                z=np.zeros(C.np-1);f=2*np.pi*rng.random(C.P) if seed%2 and not C.real else np.pi*rng.integers(0,2,C.P);z[:C.P]=np.sqrt(w)*np.cos(f)
                if not C.real:z[C.P:]=np.sqrt(w)*np.sin(f)
            elif start=='shell':z=np.resize(((m>.88)&(m<1.04))*1.,C.np-1)*rng.choice([-1.,1.],C.np-1);z[C.P:]=0
            else:z=rng.standard_normal(C.np-1)*np.resize(np.exp(-.5*((m-.96)/.06)**2),C.np-1)
            y=np.r_[-.35,z/np.linalg.norm(z)+.05*rng.standard_normal(C.np-1)/C.np**.5]
        Y.append(y)
    print(f'{lat} n={n} {mode} seed {seed} start {start}: waves {C.Nw} kept {C.pb-C.pa} parameters {C.np} grid {C.M} k grids {NK} batch {C.chunk()}',flush=True)
    if sc:S=Crystal(lat,n,mode,cq=C.Nw and float(env('CQS','1.7' if n>60 else '2')),gm=float(env('GM',str(1.06 if n>60 else 1.25 if n>20 else 1.6))),dev=dev,pol=1);S.sym=C.sym;Y=scalar(S,Y,NK,R,time.time()+60*MIN*float(env('FS','.25')),f'{lat}{n}_{mode}_{start}_s{seed}')
    run(C,Y,R,NK,OUT,END,f'{lat}{n}_{SG or mode}_{"sc-"*sc}{start.split(chr(58))[0]}_s{seed}')
