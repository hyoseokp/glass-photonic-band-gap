"""Light through a slab of the crystal in the time domain (TorchFDTD, real fields). The slab is MX x MY cubic cells wide and periodic, L cells thick, with air and absorbers on both faces.
One run holds all MX MY lateral Bloch phases (i/MX, j/MY) 2 pi/a. The incident field contains every direction with sin(theta) < .98 and both polarisations with equal power and random phases; the flux behind the slab is resolved into plane waves.
python slab.py DESIGN.json OUT.npz N MX,MY L PERIODS SEED [GPU|CPU]     N = grid cells per cubic cell; L = 0: reference without the slab (same time window, stops after 120 periods)
The solver is used through its project interface, with its dispersion-corrected operator; only the lateral profile of the source sheets is put into the plan by hand."""
import json,math,os,sys,time
from dataclasses import replace
H=os.path.dirname(os.path.abspath(__file__));sys.path[:0]=[p for p in (H,os.path.join(H,'..')) if os.path.exists(os.path.join(p,'fdtd_bands.py'))]
from fdtd_bands import np,torch,tf,tensor,C0,GENERAL,Metric
PUL,CEN,CUT,SMAX=10.,45.,4.5,.98                                                             # pulse length and centre of the time window in periods, end of the run in units of its width, largest sin(theta)
def cell(d,N,dev):
    """square roots of the averaged inverse permittivity of one cubic cell on the three sets of electric edges (diagonal part of the tensor), filling"""
    s,_,fill=tensor(d,N,dev);return [v[0,:N] for v in s],fill
def sheet(d,h,m,seed):
    """currents (Ex, Ey) of a sheet that radiates equal power into every direction and polarisation, complex, on the nodes of the two components; number of directions"""
    W=[v*d['a'] for v in m];n=[int(w*d['f0']) for w in W];i,j=np.meshgrid(*[np.arange(-v,v+1) for v in n],indexing='ij');kx,ky=i/W[0]/d['f0'],j/W[1]/d['f0'];s=np.hypot(kx,ky);on=s<SMAX;c=np.sqrt(np.where(on,1-s*s,1.));u=np.where(s>0,kx/np.where(s>0,s,1),1.);v=np.where(s>0,ky/np.where(s>0,s,1),0.)
    rng=np.random.default_rng([seed,*m]);p,q=[on*np.exp(2j*np.pi*rng.random(s.shape)) for _ in range(2)];p=p*np.sqrt(c);q=q/np.sqrt(c);o=[]
    for amp,dx,dy in ((-v*p+u*q,.5,0.),(u*p+v*q,0.,.5)):
        x,y=[np.exp(2j*np.pi*np.outer((np.arange(round(w/h))+t)*h/w,np.arange(-b,b+1))) for w,b,t in zip(W,n,(dx,dy))];o.append(x@amp@y.T)
    r=np.sqrt(np.mean([abs(z)**2 for z in o]));return [z/r for z in o],int(on.sum())
def orders(d,m,p,fmax):
    """flux along z of every plane wave (frequency, i, j), i and j in steps of 1/MX, 1/MY of 2 pi/a, from Ex, Ey, Hx, Hy on the plane p"""
    x=p['points_um'].reshape(*p['shape'][:2],3);W=[v*d['a'] for v in m];n=[int(w*fmax) for w in W];e=[np.exp(-2j*np.pi*np.outer(np.arange(-b,b+1),q)/w) for b,q,w in zip(n,(x[:,0,0],x[0,:,1]),W)]
    A=np.einsum('jb,fibc->fijc',e[1],np.einsum('ia,fabc->fibc',e[0],p['fields'].reshape(-1,*x.shape[:2],4)))/(x.shape[0]*x.shape[1]);return .5*(A[...,0]*A[...,3].conj()-A[...,1]*A[...,2].conj()).real
def run(d,N,m,L,periods,seed,dev='cuda',nf=121,band=.015,both=False):
    a,f0=d['a'],d['f0'];h=a/N;lam=1/f0/h;q=max(12,round(lam));k=q+6;z0=k+round(1.5*lam);z1=z0+L*N;zt=z1+round(.75*lam);Z=zt+6+q;S=(m[0]*a,m[1]*a,Z*h);z=lambda i:i*h-S[2]/2;cf=GENERAL.courant*3**.5
    dt=cf*h/3**.5;w=(periods-CEN)/CUT;f=f0*np.linspace(1-band,1+band,nf);sp=dict(sampling='custom',custom_frequencies_hz=(f*C0).tolist(),apodization='full',apodization_center=CEN/f0/C0,apodization_time_width=2*math.log(2)**.5*w/f0/C0)
    face={x+s:dict(kind='periodic') for x in 'xy' for s in ('_min','_max')};face.update({'z'+s:dict(kind='pml',layers=q,alpha=.3,sigma_scale=2) for s in ('_min','_max')})
    r=tf.Region(dimension='3d',size=S,mesh=h,steps=int((periods if L else min(periods,120))/f0/dt),backend=dev,precision='float32',material_sampling='yee',courant_factor=cf,boundaries=face,memory_mode='resident',execution_mode='resident',cuda_kernel='fused' if dev=='cuda' else 'torch',run_control=dict(divergence_check=False))
    src=[tf.Source(kind='plane',normal='z',name=c+str(g),center=(0,0,z(k)),size=(S[0],S[1],0),component=c,wavelength=1/f0,pulse='gaussian',time_definition='cycles',pulse_cycles=PUL,eliminate_discontinuities=True,phase=g) for c in ('Ex','Ey') for g in (0.,90.)]
    plane=lambda n,i:tf.FieldMonitor(name=n,normal='z',size=(S[0],S[1],0),center=(0,0,z(i)),spectrum=sp,record_poynting=(),record_fields=('Ex','Ey','Hx','Hy'),downsample=max(v for v in range(1,N+1) if N%v==0 and v<=max(1,lam/4)))
    mon=[plane('T',zt)]+([plane('B',z0-round(.5*lam))] if both else [])+[tf.Monitor(name=f'p{i}',center=((i-1.5)*S[0]/5,(i%2-.5)*S[1]/3,z(zt)),component='Ex') for i in range(4)]
    X,Y,_=r.shape;s=[torch.ones((1,Z+(c<2),Y,X),device=dev) for c in range(3)];fill=0.
    if L:
        e,fill=cell(d,N,dev)
        for v,c in zip(s,e):v[0,z0:z1]=c.repeat(L,m[1],m[0])
    x=tf.Simulation(tf.Project(name='slab',region=r,sources=src,monitors=mon),operator='hodge',fit=GENERAL,metric=Metric(index=d['eps']**.5,scales=tuple(s)));A,nd=sheet(d,h,m,seed)
    A=[p[...,None] for c in A for p in (c.real,c.imag)];p=x.plan;x.plan=replace(p,sources=tuple(replace(s,terms=(replace(s.terms[0],profile=b),)) for s,b in zip(p.sources,A)))
    x=x.run(monitors_only=True);s=abs(x.signals);n=len(s)//20;i=dict(N=N,m=list(m),L=L,periods=periods,window=w,seed=seed,steps=r.steps,shape=list(r.shape),fill=fill,directions=nd,middle=float(s[9*n:10*n].max()/s.max()),late=float(s[-n:].max()/s.max()),mcells=x.summary['mcells_per_second'],seconds=x.summary['seconds'],setup=x.summary['setup_seconds'])
    return f,[orders(d,m,x.field_monitor(n),f0*(1+band)) for n in ('T','B')[:1+both]],i
if __name__=='__main__':
    D,O,N,m,L,T,s=sys.argv[1:8];dev='cpu' if sys.argv[8:]==['CPU'] else 'cuda';t=time.time();os.makedirs(os.path.dirname(O) or '.',exist_ok=True);f,F,i=run(json.load(open(D)),int(N),tuple(int(v) for v in m.split(',')),int(L),float(T),int(s),dev);np.savez(O,f=f,T=F[0],info=json.dumps(i))
    print(json.dumps(i),f"peak memory {torch.cuda.max_memory_allocated()/1e9 if dev=='cuda' else 0:.1f} GB, total {time.time()-t:.0f} s",flush=True)
