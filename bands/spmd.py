"""seq.py on several GPUs, one process per GPU: every rank runs the same program, the k-points are shared out and the results exchanged.
python spmd.py NGPU (arguments as for seq.py)"""
import os,sys,time,subprocess
if 'RANK' not in os.environ:
    n=int(sys.argv[1]);gp=os.environ.get('CUDA_VISIBLE_DEVICES','0,1,2,3').split(',');port=str(20000+os.getpid()%20000)
    P=[subprocess.Popen([sys.executable,os.path.abspath(__file__)]+sys.argv[2:],env={**os.environ,'RANK':str(r),'WORLD_SIZE':str(n),'MASTER_ADDR':'127.0.0.1','MASTER_PORT':port,'CUDA_VISIBLE_DEVICES':gp[r%len(gp)],'USE_LIBUV':'0'},stdout=None if r==0 else subprocess.DEVNULL) for r in range(n)]
    while any(p.poll() is None for p in P):
        if any(p.poll() for p in P):[p.kill() for p in P if p.poll() is None];sys.exit(1)
        time.sleep(1)
    sys.exit(int(any(p.returncode for p in P)))
import torch,numpy as np
from multiprocessing.connection import Listener,Client
r,n=int(os.environ['RANK']),int(os.environ['WORLD_SIZE']);ad=f"/tmp/seq{os.environ['MASTER_PORT']}" if os.name=='posix' else ('127.0.0.1',int(os.environ['MASTER_PORT']))    # unix sockets: over TCP every exchange above 16 kB waits 40 ms for a delayed acknowledgement
if r==0:
    L=Listener(ad,backlog=n,authkey=b'seq');q=[L.accept() for _ in range(n-1)];q={c.recv():c for c in q};net=[q[i] for i in range(1,n)]
else:
    for _ in range(600):
        try:net=Client(ad,authkey=b'seq');break
        except OSError:time.sleep(.2)                                                        # rank 0 not ready yet
    net.send(r)
def gather(o):
    """list of the objects of all ranks, the same on every rank"""
    if r==0:
        o=[o]+[c.recv() for c in net];[c.send(o) for c in net];return o
    net.send(o);return net.recv()
import ho,seq,ff
def red(x,op=np.sum):return torch.from_numpy(op(np.stack(gather(x.detach().cpu().numpy())),0))
class Mix:
    def bands(s,eh,ks,E0,nb=1,dk=False,full=False):
        ks=np.asarray(ks);E0=float(E0);k=ks[r::n];o=super().bands(eh,k,E0,nb,dk,full) if len(k) else None;P=[(i,p) for i,p in enumerate(gather(o)) if p is not None]
        def join(j):
            q=[(i,p if j is None else p[j]) for i,p in P];a=np.empty((len(ks),)+q[0][1].shape[1:],q[0][1].dtype)
            for i,p in q:a[i::n]=p
            return a
        return (join(0),join(1)) if dk else join(None)
class SC(Mix,ho.Crystal):pass
class SF(Mix,ff.FF):pass
class SM(seq.Model):
    """every rank holds the matrices of its share; vectors live on the CPU so that all ranks take the same steps"""
    def __init__(s,C,y,R,K,E0,nb):K=np.asarray(K);K=K if len(K)>=n else np.resize(K,(n,3));super().__init__(C,y,R,K[r::n],float(E0),nb);s.dev=s.w.device;s.v=s.v.cpu();s.w_=s.w;s.w=s.w.cpu()
    def ham(s,z):w=s.w;s.w=s.w_;h=super().ham(z.to(s.dev));s.w=w;return h
    def fix(s,z,wt):super().fix(z,wt[r::n])
    def mx(s,*a):return red(torch.tensor([float(x) for x in a],dtype=torch.float64),np.max).tolist()
    def sm(s,x):return red(x)
    def al(s,a):return np.concatenate(gather(a))
    def edge(s,w):a=red(torch.stack([w[:,:s.nb].max(),-w[:,s.nb:].min()]).double(),np.max);return float(a[0]),-float(a[1])
    def levels(s,z):
        P=gather((s.w_ if z is None else torch.linalg.eigvalsh(s.ham(z)))[:,s.nb-1:s.nb+1].cpu().numpy());a=np.empty((sum(map(len,P)),2))
        for i,p in enumerate(P):a[i::n]=p
        return a
    def gap(s,z):
        if s.kp:return super().gap(z)
        l,u=s.edge(torch.linalg.eigvalsh(s.ham(z)));return 2*(u-l)/(u+l)
    def soft(s,z,T):
        w,V=torch.linalg.eigh(s.ham(z));a,b=s.edge(w);T=T*b;p=torch.exp((w[:,:s.nb]-a)/T);q=torch.exp((b-w[:,s.nb:])/T);A,B=red(torch.stack([p.sum(),q.sum()]).double()).tolist();l,u=a+T*np.log(A),b-T*np.log(B);S=u+l
        o=torch.cat([p/A*(-4*u/S**2),q/B*(4*l/S**2)],1);P=(V*o[:,None])@V.mH;c=(s.f*P[:,s.i,s.j].conj()).to(torch.complex64);return 2*(u-l)/S,red(torch.einsum('kp,kpd->d',c,s.B).real.double())
class Clock:
    """time of rank 0 for everybody"""
    def time(s):return gather(time.time())[0]
_t=time.time();[gather(np.zeros(4000)) for _ in range(50)];_t=(time.time()-_t)/50
if r==0:print(f'exchange of 32 kB between {n} processes: {1e3*_t:.2f} ms',flush=True)
if _t>.01 and os.name=='posix':sys.exit(1)
seq.Crystal=SC;seq.FF=SF;seq.Model=SM;seq.time=Clock();seq.lift.__globals__['Crystal']=ho.Crystal
if r:sys.argv[1]=os.devnull
if os.environ.get('EX',''):import ex;ex.main();sys.exit()
src=open(seq.__file__).read().split("if __name__=='__main__':")[1].split('sys.exit()\n',1)[1].replace('\n    ','\n')[4:]
exec(compile(src,'main','exec'),vars(seq))
