"""Slab of slab.py whose surface is displaced at random, differently in every cubic cell: r -> r - u(r), u = smooth Gaussian vector field, rms A % of the period per component, correlation length .1 a (as rough in toler.py), periodic over the whole width of the slab.
python slab_dis.py DESIGN.json OUT.npz N MX,MY L PERIODS SEED A USEED [CPU]     the reference is the L = 0 run of slab.py with the same N, MX,MY, SEED"""
import json,math,os,sys,time
sys.path[:0]=[p for p in (os.getcwd(),) if os.path.exists(os.path.join(p,'slab.py'))]
import slab
from slab import np,torch,run
import torch.nn.functional as F
def base(d,M,dev):
    """level function and its gradient (per a) on M^3 points of one cell, one layer of the neighbour added on every side; order z, y, x"""
    G=torch.tensor(d['hkl'],device=dev);c=torch.complex(*[torch.tensor(d[x],device=dev,dtype=torch.float64) for x in ('re','im')]);S=torch.tensor([M*M,M,1],device=dev);o=[]
    for a in [c]+[2j*math.pi*G[:,i]*c for i in range(3)]:
        z=torch.zeros(M**3,dtype=torch.complex128,device=dev);z.index_add_(0,((G%M)*S).sum(1),a);z.index_add_(0,((-G%M)*S).sum(1),a.conj());o.append(torch.fft.ifftn(z.view(M,M,M),norm='forward').real.permute(2,1,0).float())
    o=torch.stack(o);o[0]+=d['y0'];return F.pad(o[None],(1,)*6,mode='circular')
def noise(n,cells,A,seed,dev):
    """u and its derivatives (12 fields: u_x, u_y, u_z, d_x u_x, d_y u_x, ..) in units of a on n points per a; order z, y, x"""
    s=[c*n for c in cells[::-1]];g=torch.Generator(device='cpu').manual_seed(seed);k=torch.meshgrid(*[2*math.pi*torch.fft.fftfreq(v,1/n) for v in s[:2]],2*math.pi*torch.fft.rfftfreq(s[2],1/n),indexing='ij');k=[v.to(dev) for v in k[::-1]];w=torch.exp(-(k[0]**2+k[1]**2+k[2]**2)*.1**2/4);o=[]
    for i in range(3):
        z=torch.fft.rfftn(torch.randn(s,generator=g).to(dev))*w;r=torch.fft.irfftn(z,s=s);q=A/100/r.std();o.append(r*q);o+=[torch.fft.irfftn(1j*v*z,s=s)*q for v in k]
    return F.pad(torch.stack(o)[None],(1,)*6,mode='circular')
def at(f,x,n):
    """trilinear value of the padded periodic field f (n points per a) at the points x (..,3) = x, y, z in units of a"""
    s=f.shape[2:][::-1];x=torch.stack([(x[...,i]*n)%(s[i]-2) for i in range(3)],-1)+1;x=torch.stack([2*x[...,i]/(s[i]-1)-1 for i in range(3)],-1);return F.grid_sample(f,x[None],mode='bilinear',align_corners=True)[0]
def build(d,N,m,L,A,seed,dev,sub=4,M=256,nu=32):
    R=d['eps'];f=base(d,M,dev);C=(*m,L);u=noise(nu,(*m,L+1),A,seed,dev) if A else None;out=[torch.empty((L*N,m[1]*N,m[0]*N),device=dev) for _ in range(3)];K=N*sub;h=sub//2;t=(torch.arange(-h,K,device=dev)+.5)/K;P=torch.stack(torch.meshgrid(t,t,t,indexing='ij')[::-1],-1);fill=0.
    e=[(torch.stack(torch.meshgrid(*[torch.arange(N,device=dev)+.5*(j==i) for j in (2,1,0)],indexing='ij')[::-1],-1))/N for i in range(3)]
    for cz in range(L):
        for cy in range(m[1]):
            for cx in range(m[0]):
                o=torch.tensor([cx,cy,cz],device=dev,dtype=torch.float32)
                if u is None:g=at(f,P,M)
                else:g=at(f,P-at(u[:,::4],P+o,nu).permute(1,2,3,0),M)
                q=(.5+K*g[0]/g[1:].abs().sum(0).clamp_min(1e-9)).clamp(0,1);fill+=float(q[h:,h:,h:].mean())
                for i in range(3):
                    b=q[tuple(slice(h,None) if j==i else slice(0,K) for j in (2,1,0))].reshape(N,sub,N,sub,N,sub).mean((1,3,5))
                    if u is None:n=at(f[:,1:],e[i],M)
                    else:w=at(u,e[i]+o,nu);n=at(f[:,1:],e[i]-w[::4].permute(1,2,3,0),M);n=n-torch.stack([sum(w[4*j+1+a]*n[j] for j in range(3)) for a in range(3)])
                    n=n[i]**2/(n**2).sum(0).clamp_min(1e-18);v=1+(R-1)*b;out[i][cz*N:(cz+1)*N,cy*N:(cy+1)*N,cx*N:(cx+1)*N]=(n*(1+(1/R-1)*b-1/v)+1/v).sqrt()
    return out,fill/(L*m[0]*m[1])
class Whole:
    def __init__(s,t):s.t=t
    def repeat(s,*a):return s.t
if __name__=='__main__':
    D,O,N,m,L,T,s,A,us=sys.argv[1:10];dev='cpu' if sys.argv[10:]==['CPU'] else 'cuda';m=tuple(int(v) for v in m.split(','));t=time.time();os.makedirs(os.path.dirname(O) or '.',exist_ok=True)
    def cell(d,N,dev):o,f=build(d,N,m,int(L),float(A),int(us),dev);torch.cuda.empty_cache() if dev=='cuda' else 0;print('structure %.0f s, fill %.4f'%(time.time()-t,f),flush=True);return [Whole(v) for v in o],f
    slab.cell=cell;f,Fl,i=run(json.load(open(D)),int(N),m,int(L),float(T),int(s),dev);i.update(A=float(A),useed=int(us));np.savez(O,f=f,T=Fl[0],info=json.dumps(i));print(json.dumps(i),f"peak memory {torch.cuda.max_memory_allocated()/1e9 if dev=='cuda' else 0:.1f} GB, total {time.time()-t:.0f} s",flush=True)
