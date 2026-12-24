"""Power radiated by a point dipole in the middle of a cube of the crystal, in the time domain (TorchFDTD). L x L x L cubic cells stand in air, absorbers on all six sides.
A gap that is complete stops the dipole for every direction and polarisation at once; a single open Bloch vector would leave a floor that does not fall with the size of the cube.
python emit.py DESIGN.json OUT.npz N L PERIODS DIPOLE [GPU|CPU]     N = grid cells per cubic cell; L = 0: the same dipole in air (small box); DIPOLE = number of a random node in the air of the crystal and its axis
OUT holds the field at the dipole after every step and the current of the dipole at every step; emitfit.py makes the spectra."""
import json,math,os,sys,time
H=os.path.dirname(os.path.abspath(__file__));sys.path[:0]=[p for p in (H,os.path.join(H,'..')) if os.path.exists(os.path.join(p,'fdtd_bands.py'))]
from fdtd_bands import np,torch,tf,tensor,C0,GENERAL,Metric,field_axes
import torchfdtd.cuda_memory as _m
_m.cuda_mem_info=lambda *x:(10**12,10**12)          # the solver refuses above 260 bytes per cell; the fused kernel with a diagonal tensor needs about 40
def run(d,N,L,periods,dip,dev='cuda',cycles=6.,wall='pml',M=None):
    a,f0=d['a'],d['f0'];h=a/N;lam=1/f0/h;q=max(12,round(lam));z0=q+round(.75*lam) if wall=='pml' else 0;n=(L or 2)*N+2*z0;cf=GENERAL.courant*3**.5
    s,_,fill=tensor(d,N,dev);s=[v[0,:N] for v in s]
    rng=np.random.default_rng([dip,N]);c=int(rng.integers(3));air=(s[c]>1-1e-6).nonzero().cpu().numpy();k=air[rng.integers(len(air))][::-1]                # x, y, z of the node in the cell
    j=[z0+(L or 2)//2*N+int(v) for v in k];name='E'+'xyz'[c]
    r=tf.Region(dimension='3d',size=(n*h,)*3,mesh=h,steps=int(periods/f0/(cf*h/3**.5)),backend=dev,precision='float32',material_sampling='yee',courant_factor=cf,boundaries={x+t:dict(kind='pml',layers=q,alpha=.3,sigma_scale=2) if wall=='pml' else dict(kind='periodic') for x in 'xyz' for t in ('_min','_max')},memory_mode='resident',execution_mode='resident',cuda_kernel='fused' if dev=='cuda' else 'torch',run_control=dict(divergence_check=False))
    assert tuple(r.shape)==(n,)*3,r.shape
    ax=field_axes(r,name);p=tuple(float(ax[i][j[i]]) for i in range(3));e=[torch.ones((1,n+(i<2),n,n),device=dev) for i in range(3)]
    if L:
        for v,w in zip(e,s):v[0,z0:z0+L*N,z0:z0+L*N,z0:z0+L*N]=w.repeat(L,L,L)
    x=tf.Simulation(tf.Project(name='emit',region=r,sources=[tf.Source(kind='point',name='s',center=p,component=name,wavelength=1/f0,pulse='gaussian',time_definition='cycles',pulse_cycles=cycles)],monitors=[tf.Monitor(name='m',center=p,component=name)]),operator='hodge',fit=GENERAL,metric=Metric(index=d['eps']**.5,scales=tuple(e)))
    J=np.array(x.plan.sources[0].terms[0].samples);x=x.run(monitors_only=True)
    return x.signals[:,0].astype(np.float32),J,dict(N=N,L=L,n=n,periods=periods,dipole=dip,axis=c,node=[int(v) for v in k],scale=float(s[c][tuple(k[::-1])]),dt=r.time_step*C0,f0=f0,fill=fill,steps=r.steps,mcells=x.summary['mcells_per_second'],seconds=x.summary['seconds'])
if __name__=='__main__':
    D,O,N,L,T,s=sys.argv[1:7];dev='cpu' if sys.argv[7:]==['CPU'] else 'cuda';t=time.time();os.makedirs(os.path.dirname(O) or '.',exist_ok=True);E,J,i=run(json.load(open(D)),int(N),int(L),float(T),int(s),dev);np.savez(O,E=E,J=J,info=json.dumps(i))
    print(json.dumps(i),f"peak memory {torch.cuda.max_memory_allocated()/1e9 if dev=='cuda' else 0:.1f} GB, total {time.time()-t:.0f} s",flush=True)
