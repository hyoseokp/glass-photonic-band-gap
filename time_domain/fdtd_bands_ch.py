"""Levels of a photonic crystal at fixed Bloch vectors from time signals of the TorchFDTD solver: cubic cell, Bloch phases on the three axes, random dipoles, random probes, block matrix pencil.
python fdtd_bands.py DESIGN.json OUTDIR K N SEEDS PERIODS [GPU|CPU]     K = k-point numbers (0,1,..), N = cells per cube edge (even), SEEDS = source sets, run one after another and analysed together
One line per k-point in OUTDIR/N{N}_k{K}.jsonl, the thinned signals in OUTDIR/N{N}_k{K}.npz. gapfit.py joins the grids.
The solver is used through its public interface: empty periodic region, inverse permittivity tensor given from outside (Metric with the identity filter), soft point dipoles, point monitors.
The unit of length of the design is 1 um in the solver, so E = (1 / vacuum wavelength in um)^2 as in ho.py. k-points are in units of 2 pi / a on the cubic axes."""
import json,math,os,sys,time
import numpy as np,torch
import torchfdtd as tf
from torchfdtd.hodge import GENERAL,Metric
from torchfdtd.solver import field_axes
torch.backends.cuda.matmul.allow_tf32=False
C0=299792458e6                                                                               # um/s
CHAN=json.load(open(os.environ['CHAN'])) if os.environ.get('CHAN') else None                 # round channels cut out of the solid, file channels_silica_1.444.json
def chan(d,m,s,dev):
    """distance to the surface of the nearest channel in units of a (> 0 outside) and the unit vector away from its axis at r = (i + s)/m; far away 9"""
    o=torch.full((m,)*3,9.,device=dev,dtype=torch.float64);n=torch.zeros((3,)+(m,)*3,device=dev,dtype=torch.float64);A=np.array(CHAN['A']);w=CHAN['radius']+.04
    for h in CHAN['holes']:
        for t in d['tau']:
            c=np.array(h['c'])@A+np.array(t)
            for e in np.array(h['ends']):
                i=[torch.arange(int(np.ceil((c[j]+min(e[j],0)-w)*m-s[j])),int(np.floor((c[j]+max(e[j],0)+w)*m-s[j]))+1,device=dev) for j in range(3)];r=torch.stack(torch.meshgrid(*[(i[j].double()+s[j])/m-c[j] for j in range(3)],indexing='ij'));v=torch.tensor(e,device=dev)[:,None,None,None]
                r=r-((r*v).sum(0)/(v*v).sum()).clamp(0,1)*v;l=r.norm(dim=0);q=l-CHAN['radius'];x,y,z=torch.meshgrid(*[k%m for k in i],indexing='ij');u=q<o[x,y,z];x,y,z=x[u],y[u],z[u];o[x,y,z]=q[u];n[:,x,y,z]=(r/l.clamp_min(1e-9))[:,u]
    return o,n
def tensor(d,N,dev='cpu',dtype=torch.float32,sub=4):
    """inverse permittivity averaged over one cell, 1/eps along the interface normal and eps across it: diagonal parts on the electric edges, the others on the nodes (each shared by four edge pairs)"""
    G=torch.tensor(d['hkl'],device=dev);c=torch.complex(*[torch.tensor(d[x],device=dev,dtype=torch.float64) for x in ('re','im')]);R=d['eps']
    def field(c,m,s):
        """sum of c exp(2 pi i G r) + c.c. at r = (i + s)/m"""
        z=torch.zeros(m**3,dtype=torch.complex128,device=dev);S=torch.tensor([m*m,m,1],device=dev);c=c*torch.exp(2j*math.pi/m*(G.double()@torch.tensor(s,device=dev,dtype=torch.float64)));z.index_add_(0,((G%m)*S).sum(1),c);z.index_add_(0,((-G%m)*S).sum(1),c.conj());return torch.fft.ifftn(z.view(m,m,m),norm='forward').real
    m=N*sub;h=(.5,.5,.5);f=(.5+m*(field(c,m,h)+d['y0'])/sum(field(2j*math.pi*G[:,i]*c,m,h).abs() for i in range(3)).clamp_min(1e-9)).clamp(0,1)
    if CHAN:f=torch.minimum(f,(.5+m*chan(d,m,h,dev)[0]).clamp(0,1))
    def at(half,ij):
        q=f
        for i in range(3):
            if i not in half:q=q.roll(sub//2,i)
        q=q.view(N,sub,N,sub,N,sub).mean((1,3,5));p=[.5*(j in half) for j in range(3)];n=torch.stack([field(2j*math.pi*G[:,i]*c,N,p) for i in range(3)]);l=n.norm(dim=0).clamp_min(1e-9);n=n/l
        if CHAN:u,v=chan(d,N,p,dev);n=torch.where(u.abs()<(field(c,N,p)+d['y0']).abs()/l,v,n)                      # the nearer surface gives the normal
        e=1+(R-1)*q;p=1+(1/R-1)*q-1/e
        return [(n[i]*n[j]*p+(1/e if i==j else 0)).permute(2,1,0)[None].to(dtype) for i,j in ij]
    top=lambda v:torch.cat([v,v[:,:1]],1);s=[at((i,),[(i,i)])[0].sqrt() for i in range(3)];o=at((),[(0,1),(0,2),(1,2)])
    return (top(s[0]),top(s[1]),s[2].contiguous()),top(torch.stack([v for v in o for _ in range(4)],2)/4),float(f.mean())
CYC=6.
def signals(d,N,k,seed,periods,nsrc=8,nprobe=96,cycles=CYC,dev='cuda',prec='float32',off=True,graph=16,cf=.95,fit=None):
    """one run; every dipole is repeated at the centring translations with the phase of k, so that only modes of the primitive cell with this k are excited (e^{+iwt} part)"""
    f0=d['f0'];h=d['a']/N;face=dict(kind='bloch');k=np.asarray(k,float);dt=cf*h/3**.5
    r=tf.Region(dimension='3d',size=(d['a'],)*3,mesh=h,steps=int(periods/f0/dt),backend=dev,precision=prec,material_sampling='yee',courant_factor=cf,boundaries={x+s:face for x in 'xyz' for s in ('_min','_max')},bloch_phase=tuple(float(v) for v in 2*np.pi*k),memory_mode='resident',execution_mode='resident',cuda_kernel='torch',run_control=dict(divergence_check=False))
    rng=np.random.default_rng([seed,N]);ax={c:field_axes(r,c) for c in ('Ex','Ey','Ez')};src=[];mon=[];pos=lambda c,j:tuple(float(ax[c][i][j[i]]) for i in range(3))
    for i in range(nsrc):
        c='E'+'xyz'[rng.integers(3)];j=rng.integers(N,size=3);ph=360*rng.random();am=.5+rng.random()
        for t in d['tau']:
            t=np.array(t);q=j+np.rint(N*t).astype(int);w=q//N;src.append(tf.Source(kind='point',name=f's{len(src)}',center=pos(c,q%N),component=c,wavelength=1/f0,pulse='gaussian',time_definition='cycles',pulse_cycles=cycles,amplitude=am,phase=float((ph+360*(k@(t-w)))%360)))
    rng=np.random.default_rng(N)                                                              # the probes are the same for all source sets
    for i in range(nprobe):
        c='E'+'xyz'[rng.integers(3)];mon.append(tf.Monitor(name=f'm{i}',center=pos(c,rng.integers(N,size=3)),component=c))
    D='cuda' if dev=='cuda' else 'cpu';s,o,fill=tensor(d,N,D,torch.float64 if prec=='float64' else torch.float32)
    p=tf.Project(name='bands',region=r,sources=src,monitors=mon);x=tf.Simulation(p,operator='hodge',fit=fit or GENERAL.local(r.rectangular_courant),metric=Metric(index=d['eps']**.5,scales=s,pairs=o if off else None)).run(monitors_only=True,cuda_graph_steps=graph if dev=='cuda' else 1)
    return x.signals,r.time_step*C0,dict(fill=fill,steps=r.steps,seconds=x.summary['seconds'],setup=x.summary['setup_seconds'],mcells=x.summary['mcells_per_second'],peak=x.summary['field_peak'])
def thin(x,dt,f0,cycles,att=110.):
    """part e^{+iwt} of the signals after the pulse, moved by -f0 and thinned out to the band filled by the pulse (sum of exponentials stays one). Returns samples x probes and the time between samples"""
    B=5.4/(2*np.pi*cycles)*f0;L=int((att-8)/(2.285*2*np.pi*2*(f0-B)*dt))|1;w=np.sinc(2*f0*dt*(np.arange(L)-L//2))*np.kaiser(L,.1102*(att-8.7));w/=w.sum();q=int(1/(2.1*B*dt));n0=int(8*cycles/f0/dt)+1;x=x[n0:]*np.exp(-2j*np.pi*f0*dt*np.arange(n0,len(x)))[:,None]
    return np.stack([w@x[i*q:i*q+L] for i in range((len(x)-L)//q)]).astype(np.complex64),q*dt
def levels(Y,T,f0,bw=.05,tol=1e-5,rows=(.2,.35)):
    """frequencies within f0 (1 +- bw) from thinned signals of one or more runs: block matrix pencil over all probes and runs, then a least-squares fit of the signals with the accepted poles (rest). A pole counts as a level when it does not grow or decay (< 1e-4 per period) and comes out the same from two pencils of different shape (3e-5); noise poles fail both. Returns f, summary"""
    n=min(map(len,Y));Y=[y[:n].astype(complex)/np.sqrt((abs(y[:n])**2).mean()) for y in Y];P=[]
    for x in rows:
        r=max(2,int(x*n));c=n-r;H=[np.concatenate([y[i:i+r].reshape(-1,1) for i in range(c+1)],1) for y in Y];A=np.concatenate([a[:,:-1] for a in H],1);C=np.concatenate([a[:,1:] for a in H],1);e,V=np.linalg.eigh(A.conj().T@A);S=e.clip(0)**.5;j=S>tol*S[-1];V=V[:,j]/S[j];z=np.linalg.eigvals(V.conj().T@(A.conj().T@C)@V);P.append((np.angle(z)/(2*np.pi*T),abs(np.log(abs(z)))/(T*f0)))
    (f,g),(h,_)=P;i=np.argsort(f);f,g=f[i],g[i];e=abs(f[:,None]-h).min(1)/f0;j=(g<1e-4)&(e<3e-5);w=abs(f)<bw*f0;M=np.exp(np.outer(np.arange(n),2j*np.pi*T*f[j]));R=[np.linalg.norm(y-M@np.linalg.lstsq(M,y,rcond=None)[0])/np.linalg.norm(y) for y in Y];k=w&j
    return f0+f[k],dict(levels=int(k.sum()),growth=float(g[k].max()),change=float(e[k].max()),noise=int((w&~j).sum()),noise_growth=float(g[w&~j].min()) if (w&~j).any() else None,modes=int(j.sum()),samples=n,columns=c*len(Y),rest=float(max(R)))
def main(D,O,K,N,S,T,dev='GPU'):
    d=json.load(open(D));N=int(N);S=[int(v) for v in S.split(',')];dev='cuda' if dev=='GPU' else 'cpu';os.makedirs(O,exist_ok=True)
    for q in map(int,K.split(',')):
        t=time.time();Y=[]
        for s in S:
            x,dt,i=signals(d,N,d['k'][q],s,float(T),dev=dev);y,tau=thin(x,dt,d['f0'],CYC);Y.append(y);print(f"N {N} k-point {q} source set {s}: {i['steps']} steps, {i['seconds']:.1f} s, {i['mcells']:.0f} Mcells/s, fill {i['fill']:.4f}, {len(y)} samples",flush=True)
        n=f'{O}/N{N}_k{q}';np.savez(n+'.npz',y=np.stack(Y),tau=tau);f,m=levels(Y,tau,d['f0'])
        open(n+'.jsonl','w').write(json.dumps(dict(m,k=q,N=N,f0=d['f0'],periods=float(T),seeds=S,f=f.tolist(),mcells=i['mcells'],seconds=time.time()-t))+'\n')
        z=f**2;c=abs(z/d['f0']**2-1)<.02;print(f"  {m['levels']} levels within 5 % of f0, growth below {m['growth']:.0e} per period, same in the second pencil to {m['change']:.0e}; {m['noise']} noise poles; rest of the fit {m['rest']:.0e}; {time.time()-t:.0f} s; E within 2 %:",z[c].round(5).tolist(),flush=True)
if __name__=='__main__':main(*sys.argv[1:])
