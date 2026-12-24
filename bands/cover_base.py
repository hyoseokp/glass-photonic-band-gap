"""Covering of the Brillouin zone, simple version: no Bloch vector of the whole zone has a frequency at w0 (inside the gap), for the plane-wave model with one fixed set of plane waves.
Every frequency (singular value of eta^(1/2) (k+G) x) moves by at most L |dk|, L = |eta|^(1/2). The zone (bcc crystal; time reversal and, for sg R, the threefold axis) is covered by cubes; a cube is done when both band edges at its centre are farther from w0 than 1.02 L times
its half diagonal, else it is cut into eight. python cover_base.py FILE LINE|fX OUT.json CUT [W0^2] [MAXLEVEL]      all visible GPUs; DEV=cpu for tests"""
import sys,threading,queue
from ff import *
torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False
class Fixed(FF):
    """the wave set is the same for all k: all G within the cut-off around the centre kc of the domain; eta is made once"""
    def fix(s,kc):
        q=(torch.as_tensor(kc,device=s.dev)+s.gall)@s.B;i=(q**2).sum(-1).sort(stable=True)[1][:s.Nw];s.gfix=s.gall[i]
    def eta(s,th):
        g=s.gfix;R=th.R;ix=(((g[:,None]-g[None])%s.M)*s.S).sum(-1);N=s.Nw;I=torch.eye(N,dtype=s.c,device=s.dev);T=th[0][ix];A=torch.cholesky_inverse(torch.linalg.cholesky(I+(R-1)*T));X=I+(1/R-1)*T-A;o=[[None]*3 for _ in range(3)];n=1
        for a in range(3):
            for b in range(a,3):Y=X@th[n][ix];n+=1;Y=(Y+Y.mH)/2+(A if a==b else 0);o[a][b]=Y;o[b][a]=Y
        s.e=torch.stack([torch.stack(r) for r in o]);v=torch.randn(3,N,dtype=s.c,device=s.dev)                # (3,3,N,N); norm of eta by power iteration
        for _ in range(200):v=torch.einsum('abij,bj->ai',s.e,v);l=v.norm();v=v/l
        s.L=float(l)**.5*1.001
    def near(s,ks,E0,nb=1):
        """squares of the nb frequencies below and above the gap at the Bloch vectors ks (primitive reciprocal coordinates)"""
        q=(ks[:,None]+s.gfix)@s.B;o=(q**2).sum(-1).sort(dim=1,stable=True)[1];o=torch.cat([o[:,s.pa:s.pb],o[:,:s.pa],o[:,s.pb:]],1);q=torch.gather(q,1,o[:,:,None].expand(-1,-1,3));_,U=s.basis(q);nk,N,P=len(ks),s.Nw,2;p=P*(s.pb-s.pa);H=0;E=s.e
        for a in range(3):
            for b in range(3):Y=E[a,b][o[:,:,None],o[:,None]];H=H+U[:,a][:,:,None]*U[:,b][:,None]*Y.repeat_interleave(P,1).repeat_interleave(P,2)
        F=torch.eye(P*N-p,dtype=H.dtype,device=s.dev)*E0-H[:,p:,p:];V=H[:,p:,:p];S=torch.linalg.solve(F,V) if s.dev!='cpu' else torch.stack([torch.linalg.solve(a_,b_) for a_,b_ in zip(F,V)]);K=H[:,:p,:p]+V.mH@S;w,v=torch.linalg.eigh((K+K.mH)/2);j=torch.arange(s.nn-nb,s.nn+nb,device=s.dev)-P*s.pa;w,v=w[:,j],v[:,:,j];w=E0+(w-E0)/(1+((S@v).abs()**2).sum(1));return w.double()
def main():
    F,Lx,OUT,cut=sys.argv[1:5];l=[json.loads(x) for x in open(F) if x[:1]=='{'];l=max(l,key=lambda x:x['g']) if Lx[0]=='f' else l[int(Lx)];y=np.array(l['y']);n,R=l['n'],l['R'];assert l['lat']=='bcc';E0=float(sys.argv[5]) if len(sys.argv)>5 and float(sys.argv[5])>0 else l['E'];ML=int(sys.argv[6]) if len(sys.argv)>6 else 11
    dev=['cpu'] if os.environ.get('DEV')=='cpu' else [f'cuda:{i}' for i in range(torch.cuda.device_count())];gm=1.06 if n>60 else 1.25 if n>20 else 1.6;t0=time.time();ib=np.linalg.inv(1-np.eye(3));three=l.get('sg','')=='R';C=[]
    for d in dev:c=Fixed('bcc',n,l['mode'],cq=float(cut),gm=gm,pw=tuple(float(v) for v in os.environ.get('PW','.55,1.5').split(',')),dev=d,single=os.environ.get('DP','')!='1');c.fix(np.full(3,.5)@ib);c.eta(c.eh(y,R));C.append(c)
    c=C[0];ks=torch.as_tensor(np.random.default_rng(1).random((int(os.environ.get('NS','600')),3))@ib,device=c.dev,dtype=torch.float64)
    for _ in range(2 if len(sys.argv)<6 or float(sys.argv[5])<=0 else 0):w=torch.cat([c.near(q,E0) for q in ks.split(8)]).cpu().numpy();E0=float(w[:,0].max()+w[:,1].min())/2;print('sample of %d points: edges E %.5f %.5f, w0^2 = %.5f'%(len(ks),w[:,0].max(),w[:,1].min(),E0),f'{time.time()-t0:.0f}s',flush=True)
    u=float(np.linalg.norm(c.b[0])/2**.5);L=c.L;w0=E0**.5;print(l['tag'],'n',n,'index %.4f'%R**.5,'waves',c.Nw,'cut',cut,'kept',c.pb-c.pa,'| 2 pi / a = %.4f k_n, |eta| = %.4f, E0 %.5f'%(u,L*L,E0),f'{time.time()-t0:.0f}s',flush=True)
    bs=int(os.environ.get('BS','0')) or max(1,int(float(os.environ.get('MEM','1.6e10'))/(8*16*(2*c.Nw)**2)));m0=int(os.environ.get('M0','16'));g=np.stack(np.meshgrid(*[np.arange(m0)]*3,indexing='ij'),-1).reshape(-1,3);Z=[];tot=0;vol=0.;lo,hi=0.,9.;worst=[];m=m0
    dom=lambda g:g[(g[:,0]+1>g[:,1])&(g[:,0]+1>g[:,2])] if three else g                   # unit cube [0,1]^3 (2 pi/a): the zone up to k -> -k; with the threefold axis the part x >= y, x >= z
    g=dom(g);a,b=(int(v) for v in os.environ.get('PART','0/1').split('/'));g=g[a::b]                                      # PART=i/m: every m-th cube of the first level
    while len(g):
        k=(g+.5)/m;K=torch.as_tensor(k@ib,dtype=torch.float64);W=torch.zeros(len(g),2,dtype=torch.float64);Q=queue.Queue();[Q.put((i,i+bs)) for i in range(0,len(g),bs)];er=[]
        def work(c):
            try:
                while True:
                    try:i,j=Q.get_nowait()
                    except queue.Empty:return
                    W[i:j]=c.near(K[i:j].to(c.dev),E0).cpu()
            except Exception as e:er.append(e)
        T=[threading.Thread(target=work,args=(c,)) for c in C];[t.start() for t in T];[t.join() for t in T]
        if er:raise er[0]
        w=W.numpy().clip(0)**.5;lo,hi=max(lo,w[:,0].max()),min(hi,w[:,1].min());r=L*u*3**.5/2/m;s=np.minimum(w0-w[:,0],w[:,1]-w0);ok=s>1.02*r;tot+=len(g);vol+=ok.sum()/m**3
        print(f'cubes of side 1/{m}: {len(g)}, done {ok.sum()}, radius {r:.2e} k_n, smallest distance to w0 {s.min():.2e}; edges so far E {lo**2:.6f} {hi**2:.6f}, gap {100*(hi**2-lo**2)/E0:.4f} %; volume done {vol:.4f}; {tot} points, {time.time()-t0:.0f}s',flush=True)
        if s.min()<=0:print('NOT A GAP: a level crosses w0 at k',k[s.argmin()].tolist());break
        if ok.all():print(f'COVERED: no frequency at w0 = {w0:.6f} for any Bloch vector, {tot} points, cut {cut}, {c.Nw} waves');break
        if m>=2**ML:print('STOPPED at the finest level,',(~ok).sum(),'cubes open');break
        q=g[~ok];g=dom((2*q[:,None]+np.stack(np.meshgrid([0,1],[0,1],[0,1],indexing='ij'),-1).reshape(-1,3)[None]).reshape(-1,3));m*=2
    json.dump(dict(part=f'{a}/{b}',volume=vol,tag=l['tag'],n=n,R=R,cut=float(cut),waves=c.Nw,E0=E0,eta=L*L,points=tot,finest=m,lo=lo**2,hi=hi**2,done=bool(ok.all()),seconds=time.time()-t0,y=l['y']),open(OUT,'w'))
if __name__=='__main__':main()
