"""Second solver for the band edges, same method as MPB: H-field on the full FFT grid, inverse permittivity tensor averaged over each voxel (1/eps along the interface normal, eps across it), lowest bands by LOBPCG in double precision, started from the plane-wave vectors of ho.py.
python mp.py FILE LINE OUT.jsonl 48,64,80 [NKP]     FILE, LINE = design in a jsonl file of ho.py; checks the extremal k-points found by ho.edges"""
from ho import *
class Grid:
    def __init__(s,C,y,R,M,sub=4):
        s.C,s.M,s.dev=C,M,C.dev;dev=s.dev;v=torch.as_tensor(y,device=dev,dtype=torch.float64);v=torch.cat([v[:1],v[1:]/v[1:].norm()]);a=(v[1:1+C.P].to(torch.complex128) if C.real else torch.complex(v[1:1+C.P],-v[1+C.P:]))/2**.5;G=torch.as_tensor(C.G,device=dev)
        def field(a,m):z=torch.zeros(m**3,dtype=torch.complex128,device=dev);S=torch.tensor([m*m,m,1],device=dev);z[((G%m)*S).sum(1)]=a;z[(((-G)%m)*S).sum(1)]=a.conj();return torch.fft.ifftn(z.view(m,m,m),norm='forward').real
        m=M*sub;sh=(torch.arange(sub,device=dev)-(sub-1)/2)/m;f=torch.zeros(M,M,M,dtype=torch.float64,device=dev)
        for i in range(sub):                                                                  # fill of every voxel (centred on the grid point) from sub^3 points
            for j in range(sub):
                for k in range(sub):
                    z=field(a*torch.exp(2j*np.pi*(G[:,0]*sh[i]+G[:,1]*sh[j]+G[:,2]*sh[k])),M)+v[0]>0
                    if CHAN:x=torch.arange(M,device=dev,dtype=torch.float64)/M;x=torch.stack(torch.meshgrid(x+sh[i],x+sh[j],x+sh[k],indexing='ij'),-1).reshape(-1,3);u=[w.view(M,M,M)>0 for w in chdist(x)];z=(z|u[1])&u[0]
                    f+=z
        if os.environ.get('NOISL','')=='1':                                                  # small separate pieces of the solid taken out (periodic cell)
            from scipy.ndimage import label
            m_=(f>0).cpu().numpy();lb,k=label(m_,np.ones((3,3,3)));p=list(range(k+1))
            def root(i):
                while p[i]!=i:i=p[i]
                return i
            for ax in range(3):
                A,B=np.take(lb,0,ax),np.take(lb,-1,ax)
                for a_,b_ in {(int(u),int(v)) for u,v in zip(A[(A>0)&(B>0)],B[(A>0)&(B>0)])}:p[root(a_)]=root(b_)
            r_=np.array([root(i) for i in range(k+1)]);lb=r_[lb];z=np.bincount(lb.ravel(),weights=f.cpu().numpy().ravel(),minlength=k+1);z[0]=0;big=int(z.argmax());print('pieces',int((z>0).sum()),'share of the largest %.5f'%(z[big]/z.sum()),flush=True);f[torch.as_tensor((lb!=big)&(lb>0),device=dev)]=0.
        f/=sub**3;q=torch.as_tensor(C.G@C.b,device=dev);n=torch.stack([field(2j*np.pi*q[:,i]*a,M) for i in range(3)]);n=n/n.norm(dim=0).clamp_min(1e-9);e=1+(R-1)*f;ie=1+(1/R-1)*f;s.fill=float(f.mean());s.t={(i,j):n[i]*n[j]*(ie-1/e)+(1/e if i==j else 0) for i in range(3) for j in range(i,3)}
        r=torch.as_tensor(np.rint(np.fft.fftfreq(M)*M).astype(int),device=dev);s.g=torch.stack(torch.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3);s.em=float(e.mean())
    def setk(s,k):
        q=(torch.as_tensor(k,device=s.dev,dtype=torch.float64)+s.g)@s.C.B;s.l=q.norm(dim=1);u=torch.where(s.l[:,None]>1e-7,q/s.l.clamp_min(1e-9)[:,None],torch.tensor([0.,0.,1.],device=s.dev,dtype=q.dtype));t=torch.zeros_like(u).scatter_(-1,u.abs().argmin(-1,keepdim=True),1.);e1=torch.linalg.cross(u,t);s.e1=(e1/e1.norm(dim=-1,keepdim=True)).T;s.e2=torch.linalg.cross(u,s.e1.T).T
    def H(s,h,ch=32):
        o=[]
        for x in h.split(ch):
            x=x.view(len(x),2,-1);c=(s.l*x[:,:1]*s.e2-s.l*x[:,1:]*s.e1).view(-1,3,s.M,s.M,s.M);r=torch.fft.ifftn(c,dim=(2,3,4),norm='forward');d=torch.stack([sum(s.t[min(i,j),max(i,j)]*r[:,j] for j in range(3)) for i in range(3)],1);d=torch.fft.fftn(d,dim=(2,3,4),norm='forward').view(len(x),3,-1);o.append(torch.stack([s.l*(s.e2*d).sum(1),-s.l*(s.e1*d).sum(1)],1).view(len(x),-1))
        return torch.cat(o)
    def start(s,k,R,nb):
        """lowest nb vectors of the plane-wave matrix of ho.py"""
        C=s.C;K=torch.as_tensor(k,device=s.dev,dtype=torch.float64)[None];g,q=C.waves(K);_,U=C.basis(q);ix=(((g[:,:,None]-g[:,None])%C.M)*C.S).sum(-1);A=torch.linalg.inv(s.eh[ix]);H=(U.mT@U)*A.repeat_interleave(2,1).repeat_interleave(2,2);w,v=torch.linalg.eigh(H);v=v[0,:,:nb].to(torch.complex128);X=torch.zeros(nb,2,s.M**3,dtype=torch.complex128,device=s.dev);i=((g[0]%s.M)*torch.tensor([s.M**2,s.M,1],device=s.dev)).sum(1);X[:,0,i]=v[0::2].T;X[:,1,i]=v[1::2].T;return X.view(nb,-1)
    def lob(s,X,n,tol=2e-4,it=40):
        """LOBPCG; returns the lowest levels and the largest relative residual of the first n+1"""
        def orth(V):
            for _ in range(2):L=torch.linalg.cholesky(V.conj()@V.T);V=torch.linalg.solve_triangular(L.conj(),V,upper=False)
            return V
        X=orth(X);HX=s.H(X);P=None;pc=1/(torch.cat([s.l**2,s.l**2])/s.em+.05)
        w,v=torch.linalg.eigh(X.conj()@HX.T);X=v.T@X;HX=v.T@HX
        for i in range(it):
            Z=HX-w[:,None]*X;r=float((Z[:n+1].norm(dim=1)/w[n]).max())
            if r<tol:break
            W=Z*pc;V=W if P is None else torch.cat([W,P]);
            for _ in range(2):V=V-(V@X.mH)@X
            V=V/V.norm(dim=1,keepdim=True);g,u=torch.linalg.eigh(V.conj()@V.T);k=g>1e-10*g[-1];V=(u[:,k]/g[k]**.5).T@V;V=V-(V@X.mH)@X;HV=s.H(V);del W,Z,P;j=lambda a,b:torch.cat([torch.cat([a[0].conj()@b[0].T,a[0].conj()@b[1].T],1),torch.cat([a[1].conj()@b[0].T,a[1].conj()@b[1].T],1)]);A=j((X,V),(HX,HV));B=j((X,V),(X,V));L=torch.linalg.cholesky((B+B.mH)/2);A=torch.linalg.solve_triangular(L,(A+A.mH)/2,upper=False);A=torch.linalg.solve_triangular(L,A.mH,upper=False).mH;w,v=torch.linalg.eigh((A+A.mH)/2);v=torch.linalg.solve_triangular(L.mH,v,upper=True);nb=len(X);v=v[:,:nb];w=w[:nb];P=v[nb:].T@V;X=v[:nb].T@X;X+=P;HX=v[:nb].T@HX;HX+=v[nb:].T@HV;del V,HV
        return w.cpu().numpy(),r,i
def edge_check(C,y,R,ks,Ms,OUT=None,log=print,tag='',extra=16):
    """levels n and n+1 at the k-points for each grid"""
    out={}
    for M in Ms:
        G=Grid(C,y,R,M);G.eh=C.eh(y,R);t=time.time();w=[]
        for k in ks:G.setk(k);e,r,i=G.lob(G.start(k,R,C.n+extra),C.n);w.append([e[C.n-1],e[C.n],r,i])
        w=np.array(w);l,u=w[:,0].max(),w[:,1].min();out[M]=(float(l),float(u),100*float(2*(u-l)/(u+l)));log(f'{tag} grid {M}: fill {G.fill:.4f} edges {l:.5f} {u:.5f} gap {out[M][2]:+.3f} % (energy) on {len(ks)} k-points, residual {w[:,2].max():.1e}, iterations up to {int(w[:,3].max())}, {time.time()-t:.0f}s',flush=True)
        if OUT:open(OUT,'a').write(json.dumps(dict(tag=tag,M=M,R=R,n=C.n,lo=w[:,0].tolist(),hi=w[:,1].tolist(),k=np.asarray(ks).tolist(),gap=out[M][2]))+'\\n')
        del G;torch.cuda.empty_cache() if C.dev=='cuda' else None
    return out
if __name__=='__main__':
    torch.set_grad_enabled(False);F,L,OUT,Ms=sys.argv[1:5];m=int(sys.argv[5]) if len(sys.argv)>5 else 12;l=[json.loads(x) for x in open(F)][int(L)];C=Crystal(l['lat'],l['n'],l['mode'],cq=float(os.environ.get('CQ','2.3')),dev=os.environ.get('DEV','cuda'),single=False);y=np.array(l['y']);g,E,P=edges(C,y,l['R'],[8,12] if l['n']<200 else [5,8],l['E'],m=m,it=12);print(l['tag'],'R',l['R'],'index',l['R']**.5,'stored gap',100*l['g'],'gap at cut',C.Nw,'waves',100*g,flush=True);edge_check(C,y,l['R'],P[:2*m],[int(v) for v in Ms.split(',')],OUT,tag=l['tag'])
