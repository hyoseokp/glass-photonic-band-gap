"""Field of a light beam falling on a slab of the crystal, section y = const, TorchFDTD. The beam is a Gaussian in x and uniform in y, polarised along y at the source.
python beam.py DESIGN.json OUT.npz N MX L PERIODS ANGLE WAIST(wavelengths) AIR(wavelengths in front)"""
import slab
from slab import *
D,O,N,MX,L=sys.argv[1:6];N,MX,L=int(N),int(MX),int(L);T,TH,WA,AIR=map(float,sys.argv[6:10]);t0=time.time();dev=os.environ.get('DEV','cuda')
d=json.load(open(D));a,f0=d['a'],d['f0'];h=a/N;lam=1/f0/h;q=max(12,round(lam));k=q+6;z0=k+round(AIR*lam);z1=z0+L*N;Z=z1+round(4*lam)+q;S=(MX*a,a,Z*h);z=lambda i:i*h-S[2]/2;cf=GENERAL.courant*3**.5;dt=cf*h/3**.5
w=(T-CEN)/CUT;fr=np.array([.984,.985,.99,.995,.9985,.999,.9995,.99975,1.,1.00025,1.0005,1.00075,1.001,1.00125,1.003,1.01]);f=f0*fr
sp=dict(sampling='custom',custom_frequencies_hz=(f*C0).tolist(),apodization='full',apodization_center=CEN/f0/C0,apodization_time_width=2*math.log(2)**.5*w/f0/C0)
face={x+s:dict(kind='periodic') for x in 'xy' for s in ('_min','_max')};face.update({'z'+s:dict(kind='pml',layers=q,alpha=.3,sigma_scale=2) for s in ('_min','_max')})
r=tf.Region(dimension='3d',size=S,mesh=h,steps=int(T/f0/dt),backend=dev,precision='float32',material_sampling='yee',courant_factor=cf,boundaries=face,memory_mode='resident',execution_mode='resident',cuda_kernel='fused' if dev=='cuda' else 'torch',run_control=dict(divergence_check=False))
src=[tf.Source(kind='plane',normal='z',name='Ey'+str(g),center=(0,0,z(k)),size=(S[0],S[1],0),component='Ey',wavelength=1/f0,pulse='gaussian',time_definition='cycles',pulse_cycles=PUL,eliminate_discontinuities=True,phase=g) for g in (0.,90.)]
mon=[tf.FieldMonitor(name='Y',normal='y',size=(S[0],0,(Z-2*q-4)*h),center=(0,0,0),spectrum=sp,record_poynting=(),record_flux=False,record_fields=('Ex','Ey','Ez'),downsample=int(os.environ.get('DOWN','2'))),tf.Monitor(name='p',center=(0,0,z(z1+round(2*lam))),component='Ey')]
X,Y,_=r.shape;s=[torch.ones((1,Z+(c<2),Y,X),device=dev) for c in range(3)];e,fill=cell(d,N,dev)
for v,c in zip(s,e):v[0,z0:z1]=c.repeat(L,1,MX)
mat=(1/s[1][0,:Z,Y//2]**2).cpu().numpy()                                                    # relative inverse of the averaged inverse permittivity in the section (z, x)
x=tf.Simulation(tf.Project(name='beam',region=r,sources=src,monitors=mon),operator='hodge',fit=GENERAL,metric=Metric(index=d['eps']**.5,scales=tuple(s)))
u=(np.arange(X)-X/2)*h*f0;c=u+math.tan(math.radians(TH))*AIR/1.;g=np.exp(-(c*math.cos(math.radians(TH))/WA)**2)*np.exp(2j*np.pi*math.sin(math.radians(TH))*u);A=[np.repeat(v[:,None],Y,1)[...,None] for v in (g.real,g.imag)]
p=x.plan;print([np.shape(v.terms[0].profile) for v in p.sources],r.shape,r.steps,flush=True);x.plan=replace(p,sources=tuple(replace(v,terms=(replace(v.terms[0],profile=b),)) for v,b in zip(p.sources,A)))
x=x.run(monitors_only=True);m=x.field_monitor('Y');y=abs(x.signals[:,0]);n=len(y)//20
np.savez(O,F=m['fields'].astype(np.complex64),points=m['points_um'],shape=m['shape'],fr=fr,mat=mat,info=json.dumps(dict(N=N,MX=MX,L=L,T=T,angle=TH,waist=WA,air=AIR,lam=lam,k=k,z0=z0,z1=z1,Z=Z,h=h,late=float(y[-n:].max()/y.max()),mcells=x.summary['mcells_per_second'],seconds=x.summary['seconds'])))
print('late %.1e'%(y[-n:].max()/y.max()),x.summary['mcells_per_second'],'%.0f s'%(time.time()-t0),flush=True)
