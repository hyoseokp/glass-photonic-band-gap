"""Complete gap of imperfect crystals: other fill or index, strained lattice, randomly displaced surfaces, printing with a blurred voxel. Corrected interface rule (ff.py), search over the whole zone.
python toler.py DESIGN.jsonl CUT OUT.jsonl KIND AMPS     KIND and AMPS (list; the scan ends once the gap is below -STOP per cent):
  fill            shift of the level function (dose)
  index           refractive index of the solid
  strain:XYZ      shrinkage in per cent along the cubic direction XYZ (negative: stretching), the shape follows the lattice
  rough:SEED:CELL rms displacement of the surface in per cent of the cubic period a, per component of a smooth random vector field, correlation length LC (.1 a); the field repeats with the primitive (p) or the cubic (c) cell; same fill
  voxel:XYZ:W     dose = structure folded with a Gaussian of width W (FWHM in per cent of a) across XYZ and AMP times W along XYZ, threshold at the same fill
  blur            same with a round voxel, AMP = its FWHM in per cent of a"""
from ff import *
Y0=np.zeros(1);env=os.environ.get
if env('DEV','cuda')!='cpu':os.environ.setdefault('MEM','3e10')                             # bytes per batch: FF.solve holds 6 matrices per k-point (7.5 with vectors), chunk() of ho.py counts 3.2 and runs out of memory for more than 1400 waves
class TF(FF):
    """FF for a level function given on the grid, on a lattice that may be strained: r' = r S"""
    def __init__(s,l,cq,cell='p',S=None,dev='cuda',single=True):
        n=l['n'];gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6));v=np.array(l['y']);s.l,s.R=l,l['R'];B=Crystal(l['lat'],n,l['mode'],cq=1.,gm=gm,dev='cpu');s.base=B;s.a0=B.kn*dict(sc=1,bcc=2**(1/3),fcc=4**(1/3))[l['lat']]
        if cell=='c':super().__init__('sc',n*dict(bcc=2,fcc=4)[l['lat']],'P1',cq=cq,gm=.8,dev=dev,single=single)
        else:super().__init__(l['lat'],n,'P1',cq=cq,gm=gm,dev=dev,single=single)
        s.y0=v[0];v=v[1:]/np.linalg.norm(v[1:]);s.a=v/2**.5+0j if B.real else (v[:B.P]-1j*v[B.P:])/2**.5;s.q=B.G@B.b;s.g=np.rint(s.q@np.linalg.inv(s.b)).astype(int);s.A=np.linalg.inv(s.b).T;s.C0=None;assert abs(s.g@s.b-s.q).max()<1e-9
        s.St=np.eye(3) if S is None else S
        if S is not None:
            s.b=s.b@np.linalg.inv(S);s.B=torch.as_tensor(s.b,device=dev,dtype=torch.float64);m=int(np.ceil((cq+1.3)*np.linalg.norm(np.linalg.inv(s.b).T,axis=1).max()));r=np.arange(-m,m+1);g=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);s.gall=torch.as_tensor(g[np.linalg.norm(g@s.b,axis=1)<cq+1.2],device=dev);r=np.rint(np.fft.fftfreq(s.M)*s.M).astype(int);q=((np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)@s.b)**2).sum(1);s.D=torch.as_tensor(np.where(q<(2*cq+.6)**2,np.exp(.5*(2*np.pi*s.w)**2*q),0.),device=dev)
    def level(s,y=None):return s.psi+s.t,((s.gr**2).sum(0)+.1).sqrt()
    def grad_g(s,y=None):return s.gr if s.nv is None else s.nv
    def put(s,psi,gr,fill=None):
        """psi and its gradient (undeformed coordinates) on the grid, scaled to rms 1; the level is moved until the fill is right"""
        c=float((psi-psi.mean()).square().mean()**.5);s.psi=psi/c;s.gr=torch.einsum('ij,jxyz->ixyz',torch.as_tensor(np.linalg.inv(s.St),device=s.dev),gr/c);s.t=0.;s.nv=None
        if fill is not None:
            a,b=-1-float(s.psi.max()),1-float(s.psi.min())
            for _ in range(45):
                s.t=(a+b)/2
                if s.fill(Y0)>fill:b=s.t
                else:a=s.t
        return s
    def sums(s,g,c,q):
        """sum of c exp(2 pi i g.r) on the grid and its gradient; the values on the grid points are exact also for waves beyond the grid"""
        z=torch.zeros(4,s.M**3,dtype=torch.complex128,device=s.dev);i=torch.as_tensor((g%s.M)@np.array([s.M**2,s.M,1]),device=s.dev);c=torch.as_tensor(c,device=s.dev);q=torch.as_tensor(q,device=s.dev)*2j*np.pi;z.index_add_(1,i,torch.stack([c]+[c*q[:,k] for k in range(3)]));z=torch.fft.ifftn(z.view(4,s.M,s.M,s.M),dim=(1,2,3),norm='forward').real;return z[0],z[1:]
    def plain(s,shift=0.):
        p,g=s.sums(np.vstack([s.g,-s.g]),np.r_[s.a,s.a.conj()],np.vstack([s.q,-s.q]));return s.put(p+s.y0+shift,g)
    def at(s,x):
        """level function and gradient at the points x (3,N), cartesian"""
        p=torch.empty(x.shape[1],dtype=torch.float64,device=s.dev);d=torch.empty(3,x.shape[1],dtype=torch.float64,device=s.dev);q=torch.as_tensor(s.q,device=s.dev);a=torch.as_tensor(s.a,device=s.dev)
        for j in range(0,x.shape[1],20000):e=torch.exp(2j*np.pi*(x[:,j:j+20000].T@q.T))*a*2;p[j:j+20000]=e.real.sum(1);d[:,j:j+20000]=(-2*np.pi*(e.imag@q)).T
        return p+s.y0,d
    def rough(s,sig,seed,lc=.1):
        """phi(r - v(r)); v has rms sig a per component and covariance exp(-r^2 / 2 (lc a)^2)"""
        f0=s.plain().fill(Y0);x=lc*s.a0;m=int(np.ceil(5.5/(2*np.pi*x)*np.linalg.norm(s.A,axis=1).max()));r=np.arange(-m,m+1);g=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);b0=np.linalg.inv(s.A).T;q=g@b0;k=2*np.pi*np.linalg.norm(q,axis=1)*x;W=np.exp(-k**2/2);tot=W[k<5.5].sum();h=np.array([tuple(v)>(0,0,0) for v in g])&(k<5.5);g,q,W=g[h],q[h],W[h];o=np.lexsort((g[:,2],g[:,1],g[:,0],k[h].round(6)));g,q,W=g[o],q[o],W[o]
        z=np.random.default_rng(seed).standard_normal((2,3,len(g)));c=sig*s.a0*(z[0]+1j*z[1])/2**.5*np.sqrt(W/tot);V=[s.sums(np.vstack([g,-g]),np.r_[c[j],c[j].conj()],np.vstack([q,-q])) for j in range(3)];v=torch.stack([a for a,_ in V]).view(3,-1);dv=torch.stack([d for _,d in V]).view(3,3,-1)    # dv[j,i] = d_i v_j
        i=torch.arange(s.M,device=s.dev,dtype=torch.float64)/s.M;f=torch.stack(torch.meshgrid(i,i,i,indexing='ij')).view(3,-1);p,d=s.at(torch.as_tensor(s.A.T,device=s.dev)@f-v);gr=d-torch.einsum('jin,jn->in',dv,d);M=(s.M,)*3;s.put(p.view(M),gr.view(3,*M),f0);t=s.theta(None);u=torch.exp(-((s.psi+s.t)/s.level()[1]/s.w)**2/2);nv=((s.gr*v.view(3,*M)).sum(0)/s.level()[1]);s.rn=float((u*nv**2).sum()/u.sum())**.5/s.a0;return s
    def voxel(s,wt,wl,n,Mf=0):
        """structure folded with a Gaussian of FWHM wt across and wl along the direction n (units of a), threshold at the same fill"""
        f0=s.plain().fill(Y0);u0=s.gr
        if s.C0 is None:
            Mf=Mf or 2*s.M;F=TF.__new__(TF);F.__dict__.update(s.__dict__);F.M=Mf;F.w=.35*s.kn/Mf;F.plain();t=torch.fft.fftn(F.theta(None),norm='forward').reshape(-1);r=np.rint(np.fft.fftfreq(Mf)*Mf).astype(int);g=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);s.C0=(g,t.cpu().numpy(),g@np.linalg.inv(s.A).T)
        g,t,q=s.C0;n=np.array(n,float);n/=np.linalg.norm(n);ql=(q@n)**2;qt=(q**2).sum(1)-ql;x=2*np.pi**2*(s.a0/2.35482)**2*(wt**2*qt+wl**2*ql);k=x<30;p,d=s.sums(g[k],t[k]*np.exp(-x[k]),q[k]);s.put(p,d,f0)
        un=lambda a:a/a.norm(dim=0).clamp_min(1e-9);p,g=s.level();e=torch.exp(-(p/g/(.03*s.a0))**2/2);s.nv=u0.norm(dim=0)*un(e*un(s.gr)+(1-e)*un(u0));return s      # normals: exact at the new surface, those of the undamaged crystal away from it (a normal field that dies out between the surfaces converges badly)
def rot(l,K,C):
    """images of the k-points under the threefold axis"""
    if l.get('sg')!='R':return K
    Z=np.roll(np.eye(3),1,0);ib=np.linalg.inv(C.base.b);return np.vstack([K@C.base.b@np.linalg.matrix_power(Z,j).T@ib for j in range(3)])
def zone(C,R,E0,NK,m=48,it=10,rnd=500,seed=0,old=None):
    """as edges() of ho.py, but returns the extrema sorted by their final level: gap, lower and upper edge, k-points and levels of both edges"""
    eh=C.eh(Y0,R);K=C.mesh(NK,rnd,seed) if NK else np.zeros((0,3));K=K if old is None else np.vstack([K,old]);h0=1/max(NK or [12])
    if C.sym:K=C.sym.irr(K);K=K[np.sort(np.unique(K.round(5),axis=0,return_index=True)[1])]
    for q in ([] if old is None else [old]*2)+[K]*4:                                         # the energy of the elimination comes from the known extrema first
        w=C.bands(eh,q,E0);l,u=w[:,0].max(),w[:,1].min();e=(l+u)/2;ok=abs(e-E0)<.004*E0 and q is K;E0=e
        if ok:break
    P,sd=[],[]
    for b,sg in ((0,1),(1,-1)):
        p=[]
        for i in np.argsort(-sg*w[:,b]):
            if not p or near(K[i],np.array(p)).min()>.5*h0:p.append(K[i])
            if len(p)==m:break
        P+=p;sd+=[b]*len(p)
    P,sd=np.array(P),np.array(sd);sg=1-2*sd;r=np.arange(len(P));w,g=C.bands(eh,P,E0,1,True);v=sg*w[r,sd];g=sg[:,None]*g[r,sd];h=np.full(len(P),.25*h0)*np.linalg.norm(C.b,axis=1).mean();ib=np.linalg.inv(C.b)
    for j in range(it):
        if j in(3,6):                                                                        # the better half goes on
            c=np.concatenate([np.where(sd==b)[0][np.argsort(-v[sd==b])][:max(12,m>>(j//3))] for b in (0,1)]);P,sd,sg,v,g,h=P[c],sd[c],sg[c],v[c],g[c],h[c];r=np.arange(len(P))
        Q=P+(h/np.linalg.norm(g,axis=1).clip(1e-12))[:,None]*g@ib;w,g2=C.bands(eh,Q,E0,1,True);v2=sg*w[r,sd];up=v2>v;P[up],v[up],g[up]=Q[up],v2[up],(sg[:,None]*g2[r,sd])[up];h=np.where(up,1.5*h,.35*h)
    o=[np.where(sd==b)[0][np.argsort(-v[sd==b])] for b in (0,1)];l,u=float(v[o[0][0]]),float(-v[o[1][0]]);return dict(g=2*(u-l)/(u+l),lo=l,up=u,E=(l+u)/2,kl=P[o[0]].round(5).tolist(),ku=P[o[1]].round(5).tolist(),vl=v[o[0]].round(7).tolist(),vu=(-v[o[1]]).round(7).tolist(),nk=len(K))
def main(F,cut,OUT,kind,amps):
    torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False;dev=env('DEV','cuda');l=json.loads(open(F).readline());k=kind.split(':');cut=float(cut);stop=float(env('STOP','.3'))/100;NK=[int(v) for v in env('NK','8,12').split(',')] if env('NK','8,12')!='0' else [];par=dict(m=int(env('ME','48')),it=int(env('IT','10')),rnd=int(env('RND','500')) if NK else 0);t0=time.time();P=None;cell=k[2] if k[0]=='rough' else 'p';C=None;kv=np.array(l['kv']) if l.get('kv') else None
    for A in [float(v) for v in amps.split(',')]:
        S=None;R=l['R'];E=l['E'] if P is None else E
        if k[0]=='strain':n=np.array([int(v) for v in k[1].replace('-1','2')],float);n[n==2]=-1;n/=np.linalg.norm(n);S=np.eye(3)-A/100*np.outer(n,n)
        if C is None or S is not None:C=TF(l,cut,cell,S,dev,single=env('DP','')!='1')
        f0=l['fill']
        if k[0]=='rough':C.rough(A/100,int(k[1]),float(env('LC','.1')))
        elif k[0] in('voxel','blur'):n=[int(v) for v in k[1]] if k[0]=='voxel' else [0,0,1];w=float(k[2])/100 if k[0]=='voxel' else A/100;C.voxel(w,w*(A if k[0]=='voxel' else 1),n)
        else:C.plain(A if k[0]=='fill' else 0.)
        if k[0]=='index':R=A*A
        if l.get('sg')=='R' and cell=='p' and (k[0] in('fill','index','blur') or k[1]=='111'):C.sym=C.sym if C.sym else Sym(C.base,'R')
        f=C.fill(Y0);E=l['E']*(1+(l['R']-1)*f0)/(1+(R-1)*f)*np.linalg.det(C.St)**(-2/3) if P is None or k[0] in('index','fill','strain') else E;fold=(lambda K:K) if cell=='p' else (lambda K:K@C.base.b@np.linalg.inv(C.b));old=[] if kv is None else [fold(rot(l,kv,C))]
        if P is not None:old.append(P)
        z=zone(C,R,E,NK,old=np.vstack(old) if old else None,**par);P=np.vstack([z['kl'][:24],z['ku'][:24]]);E=z['E'];o=dict(design=l['tag'],n=l['n'],cut=cut,kind=kind,amp=A,R=R,fill=f,rn=getattr(C,'rn',None),waves=C.Nw,NK=NK,t=time.time()-t0,**z);open(OUT,'a').write(json.dumps(o)+'\n')
        print(l['tag'],kind,'%g'%A,'index %.4f fill %.4f gap %+.4f %% (energy) edges %.5f %.5f, %d k-points, %d waves'%(R**.5,f,100*z['g'],z['lo'],z['up'],z['nk'],C.Nw),('rms normal displacement %.3f %% of a'%(100*C.rn)) if k[0]=='rough' else '',f'{time.time()-t0:.0f}s',flush=True)
        if z['g']<-stop:break
    print('TOLER DONE',f'{time.time()-t0:.0f}s',flush=True)
if __name__=='__main__':main(*sys.argv[1:6])
