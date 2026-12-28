"""Covering of the Brillouin zone, second-order model around every centre, double precision, for graphics cards.
D(k) = [[0, C^+ eta],[C, 0]], C = (k+G) x, metric (1, eta); its positive eigenvalues are the frequencies; D(k+q) = D(k) + q.D' exactly, |q.D'| <= L|q|.
At a centre: P = all levels in the window |w - w0| < Dl (their number is confirmed by the law of inertia), Q = the rest. w0 is an eigenvalue of D(k+q) only if the Schur complement is singular:
  M(q) - rest,  M(q) = th - w0 + q.V - sum q_i q_j W_ij,  W_ij = D'_i,PQ (D_QQ - w0)^-1 D'_j,QP  (solved exactly),  -c B(q) <= rest <= c B(q),  B(q) = |q.D'_QP|^2,  c = e/(Dl (Dl - e)), e = L|q|.
Box with centre c, half sides h: S = |M(c)|^-1/2. M(q) - rest stays regular in the box if |S (M(q) - M(c) - rest) S| < 1; every part is convex in q, so the corners give the maximum.
python cover2.py FILE LINE OUT CUT W0^2      env: M0 cubes per axis, MB block, IT solves, PART=i/m, SAMPLE=n (n random cubes), ML finest level, DEV"""
import os,sys,json,time,hashlib
from cover_base import *
torch.set_grad_enabled(False);ev=os.environ.get;C128=torch.complex128
CR=torch.tensor(np.stack(np.meshgrid([1.,-1.],[1.,-1.],[1.,-1.],indexing='ij'),-1).reshape(-1,3))
def her(a):return (a+a.mH)/2
def nrm(X,p=6):
    """upper bound of the spectral norm of Hermitian matrices: |X| <= |X^(2^p)|_F^(1/2^p)"""
    l=0.
    for i in range(p):n=torch.linalg.matrix_norm(X).clamp_min(1e-300);X=X/n[...,None,None];l=l+n.log()/2**i;X=X@X
    return (l+torch.linalg.matrix_norm(X).clamp_min(1e-300).log()/2**p).exp()*(1+1e-9)
def neg(H,E,p,l):
    """number of eigenvalues of H below E (law of inertia); Cholesky fails if the outer plane-wave blocks are not definite"""
    n=len(H);V=H[p:,:p];A=H[p+l:,p+l:]-E*torch.eye(n-p-l,dtype=H.dtype,device=H.device);b=V[l:]
    if l:Cc=H[p+l:,p:p+l];L=torch.linalg.cholesky(E*torch.eye(l,dtype=H.dtype,device=H.device)-H[p:p+l,p:p+l]);T=lambda x:torch.cholesky_solve(x,L);A=A+Cc@T(Cc.mH);b=b+Cc@T(V[:l])
    F=torch.linalg.cholesky(her(A));X=torch.linalg.solve_triangular(F,b,upper=False);K=H[:p,:p]-E*torch.eye(p,dtype=H.dtype,device=H.device)-X.mH@X
    if l:X=torch.linalg.solve_triangular(L,V[:l],upper=False);K=K+X.mH@X
    return l+int((torch.linalg.eigvalsh(her(K))<0).sum())
class Model(Fixed):
    def fix(s,kc):q=(torch.as_tensor(kc,device=s.dev)+s.gall)@s.B;s.gfix=s.gall[(q**2).sum(-1).round(decimals=9).sort(stable=True)[1][:s.Nw]]    # rounding: the choice inside a shell of equal length must not depend on the machine
    def eta(s,th):
        super().eta(th);s.E=s.e.permute(0,2,1,3).reshape(3*s.Nw,3*s.Nw);s.E=her(s.E);v=torch.randn(3*s.Nw,1,dtype=C128,device=s.dev);V=torch.linalg.qr(torch.cat([v,s.E@v],1))[0]
        for _ in range(12):V=torch.linalg.qr(torch.cat([V[:,-24:],s.E@V[:,-24:]],1))[0];x,Z=torch.linalg.eigh(her(V.mH@(s.E@V)));V=V@Z
        torch.linalg.cholesky(s.E-1e-3*torch.eye(3*s.Nw,dtype=C128,device=s.dev))                       # eta must be positive definite
        l=float(x[-1])
        while True:                                                                                 # l is above the norm if l - eta is positive definite (Cholesky)
            l*=1+1e-5
            if int(torch.linalg.cholesky_ex(l*torch.eye(3*s.Nw,dtype=C128,device=s.dev)-s.E)[1])==0:break
            l*=1+1e-4
        s.L=l**.5
    def model(s,k,E0,mb,it,tol=1e-8,raw=False):
        N=s.Nw;w0=E0**.5;dv=s.dev;q=(k+s.gfix)@s.B;o=(q**2).sum(-1).sort(stable=True)[1];o=torch.cat([o[s.pa:s.pb],o[:s.pa],o[s.pb:]]);h,U=s.basis(q[None])
        h,U=h[0].to(C128),U[0].to(C128);p=2*(s.pb-s.pa);idx=(2*o[:,None]+torch.arange(2,device=dv)).reshape(-1);iu=torch.argsort(idx)
        up=lambda B,Y:(B[:,:,None]*Y[None]).view(3,N,2,-1).sum(2).reshape(3*N,-1)                    # coefficients (2N, m) -> vectors (3N, m)
        dn=lambda B,X:(B.conj()[:,:,None]*X.view(3,N,1,-1).expand(3,N,2,-1).reshape(3,2*N,-1)).sum(0)
        H=0
        for a in range(3):
            for b in range(3):H=H+U[a].conj()[:,None]*U[b][None]*s.e[a,b].repeat_interleave(2,0).repeat_interleave(2,1)
        H=her(H)[idx][:,idx];V=H[p:,:p];F=E0*torch.eye(2*N-p,dtype=C128,device=dv)-H[p:,p:];LU=torch.linalg.lu_factor(F);S=torch.linalg.lu_solve(*LU,V);x,Z=torch.linalg.eigh(her(H[:p,:p]+V.mH@S)-E0*torch.eye(p,dtype=C128,device=dv))
        def inv(R):y,f=R[:p],R[p:];g=torch.linalg.lu_solve(*LU,f);a=Z@((Z.mH@(y+S.mH@f))/x[:,None]);return torch.cat([a,S@a-g])    # (H - E0)^-1 R
        c=int((x<0).sum());g=mb//2;g=min(g,c,p-c);mb=2*g;Y=Z[:,c-g:c+g];Y=torch.cat([Y,S@Y])
        for i in range(it):
            Y=torch.linalg.qr(inv(Y))[0]
        HY=H@Y;t,Cc=torch.linalg.eigh(her(Y.mH@HY));Y,HY=Y@Cc,HY@Cc;w=t.clamp_min(1e-12)**.5;rj=torch.linalg.vector_norm(HY-Y*t,dim=0)/w/2**.5
        d=(w-w0).abs();ds,j=d.sort();bad=(rj[j]>tol).nonzero();n=int(bad[0]) if len(bad) else mb-2
        cap=min(w0-float(w[0]),float(w[-1])-w0);n=min(n,int((ds<cap).sum())-1);gp=ds[max(0,n-12):n+1];i=int((gp[1:]-gp[:-1]).argmax())+max(0,n-12);Dl=float(ds[i]+ds[i+1])/2;hw=float(ds[i+1]-ds[i])/2;j=j[:i+1].sort()[0];m=len(j)
        lo,hi=neg(H,(w0-Dl)**2,p,2*s.pa),neg(H,(w0+Dl)**2,p,2*s.pa);below=int((w[j]<w0).sum())
        if raw:return w[j],lo
        if hw<=10*float(rj[j].norm()):raise RuntimeError('window end too close to a level')
        if hi-lo!=m or lo+below!=s.nn:raise RuntimeError(f'levels below w0 {lo+below}, expected {s.nn}; in the window {hi-lo}, found {m}; at {k.tolist()}')
        r=float(torch.linalg.matrix_norm((HY-Y*t)[:,j]/w[j]/2**.5));Y=Y[:,j][iu];w=w[j]
        a=up(h,Y)/2**.5;z=up(U,Y)/w/2**.5;ez=s.E@z;cr=lambda i,v:(lambda v:torch.stack([[0*v[0],-v[2],v[1]],[v[2],0*v[0],-v[0]],[-v[1],v[0],0*v[0]]][i]))(v.view(3,N,-1)).reshape(3*N,-1)
        b1=torch.stack([-cr(i,ez) for i in range(3)]);b2=torch.stack([cr(i,a) for i in range(3)])   # D'_i Y = (C_i^+ eta z, C_i a)
        VV=torch.stack([her(a.mH@b1[i]+ez.mH@b2[i]) for i in range(3)]);b1=b1-a@VV;b2=b2-z@VV
        T1=torch.cat(list(b1),1);T2=torch.cat(list(b2),1);E2=s.E@T2;y=dn(h,T1);R=w0*y+dn(U,E2);c1=inv(R[idx])[iu]
        x1=up(h,c1)-(T1-up(h,y))/w0;x2=(up(U,c1)-T2)/w0
        W=(T1.mH@x1+E2.mH@x2);B=T1.mH@T1+E2.mH@T2;chk=float(torch.linalg.matrix_norm(W-W.mH)/torch.linalg.matrix_norm(W))
        if chk>1e-9:raise RuntimeError('inaccurate solve %.1e'%chk)
        W,B=her(W).view(3,m,3,m).permute(0,2,1,3),her(B).view(3,m,3,m).permute(0,2,1,3);return dict(w=w,V=VV,W=W,B=B,Dl=Dl,r=r,L=s.L,w0=w0,chk=chk,m=m,a=a,z=z)
def boxes(D,h,bs=64,cap=60000,nmax=2**12,dv=None):
    """is w0 excluded in the whole cube of half side h? returns done, boxes, finest"""
    dv=dv or D['w'].device;V,W,B=(D[x].to(dv) for x in 'VWB');w=D['w'].to(dv);m=D['m'];Dl,L=D['Dl'],D['L'];sg=CR.to(dv);Wd=W+W.transpose(0,1);G0=torch.diag(w-D['w0']).to(C128);q8=torch.zeros(1,3,dtype=torch.float64,device=dv);n=1;tot=0;eps=1e-9+11*D['r'];todo=[(q8,1)]
    while todo:
        c,n=todo.pop();hs=h/n
        if len(c)>bs:todo.append((c[bs:],n));c=c[:bs]
        tot+=len(c);cc=c.to(C128);M=G0+torch.einsum('ki,iab->kab',cc,V)-torch.einsum('ki,kj,ijab->kab',cc,cc,W);l,Z=torch.linalg.eigh(her(M));S=Z*(l.abs().clamp_min(1e-300)**-.5)[:,None]
        e=L*(c.norm(dim=1)+3**.5*hs)
        if float(e.max())>=.7*Dl:return False,tot,n
        rho=e/(Dl*(Dl-e));tr=lambda X:torch.einsum('kpa,kcpq,kqb->kcab',S.conj(),X,S)
        G=V[None]-torch.einsum('kj,ijab->kiab',cc,Wd);SG=torch.einsum('kpa,kipq,kqb->kiab',S.conj(),G,S);n1=nrm(torch.einsum('ci,kiab->kcab',(sg[:4]*hs).to(C128),SG)).amax(1)
        s4=(sg[:4]*hs).to(C128);n2=nrm(tr(torch.einsum('ci,cj,ijab->cab',s4,s4,B)[None].expand(len(c),-1,-1,-1))).amax(1)/Dl
        qc=(c[:,None]+sg[None]*hs).to(C128);n3=nrm(tr(torch.einsum('kci,kcj,ijab->kcab',qc,qc,B))).amax(1)*rho;n0=eps/l.abs().amin(1);ok=n0+n1+n2+n3<1-1e-6
        if (~ok).any():
            f=c[~ok];cb=f.to(C128);X=torch.einsum('ki,kj,ijab->kab',cb,cb,B);Sf=S[~ok];r0=nrm(Sf.mH@X@Sf)*(L*f.norm(dim=1)/(Dl*(Dl-L*f.norm(dim=1))))
            if (r0>.8).any() or n*2>nmax or tot>cap:return False,tot,n
            todo.append(((f[:,None]+sg[None]*hs/2).reshape(-1,3),2*n))
    return True,tot,n
def load(F,i):
    s=open(F).read().strip()
    try:l=json.loads(s);l=l if isinstance(l,list) else [l]
    except json.JSONDecodeError:l=[json.loads(x) for x in s.splitlines() if x[:1]=='{']
    return l[i]
def make(F,i,cut,dev):
    l=load(F,int(i));n=l['n'];assert l['lat']=='bcc' and not SH;ib=np.linalg.inv(1-np.eye(3));gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6));c=Model('bcc',n,l['mode'],cq=float(cut),gm=gm,pw=tuple(float(v) for v in ev('PW','.5,1.6').split(',')),dev=dev,single=False,M=int(ev('MG','0')));c.fix(np.full(3,.5)@ib)
    if l.get('sg','')=='R':
        assert not CHAN;v=np.array(l['y'])[1:];assert abs(Sym(c,'R').proj(v)-v).max()<1e-6*abs(v).max(),'no threefold axis'
    key=hashlib.sha256(repr((l['y'],l['R'],n,l['mode'],gm,float(cut),c.M,ev('FFD'),ev('CHAN'),c.gfix.tolist())).encode()).hexdigest();c.key=key;f=ev('CACHE') and f"{ev('CACHE')}/{key[:24]}.pt"
    if f and os.path.exists(f):g,c.e,c.E,c.L=torch.load(f,map_location=dev);assert g==key
    else:
        c.eta(c.eh(np.array(l['y']),l['R']))
        if f:torch.save((key,c.e,c.E,c.L),f+f'.{os.getpid()}');os.replace(f+f'.{os.getpid()}',f)
    return l,c,ib
def main():
    F,i,OUT,cut,E0=sys.argv[1:6];E0=float(E0);dev=ev('DEV','cuda');t0=time.time();l,c,ib=make(F,i,cut,dev);u=float(np.linalg.norm(c.b[0])/2**.5);m0=int(ev('M0','16'));mb=int(ev('MB','240'));it=int(ev('IT','16'));ML=int(ev('ML','9'))
    print(l['tag'],'n',c.nn,'index %.4f'%l['R']**.5,'waves',c.Nw,'kept',c.pb-c.pa,'L %.5f'%c.L,'2pi/a %.4f'%u,'E0',E0,f'{time.time()-t0:.0f}s',flush=True)
    g=np.stack(np.meshgrid(*[np.arange(m0)]*3,indexing='ij'),-1).reshape(-1,3);dom=(lambda g:g[(g[:,0]+1>g[:,1])&(g[:,0]+1>g[:,2])]) if l.get('sg','')=='R' else (lambda g:g);g=dom(g);full=len(g);a,b=(int(v) for v in ev('PART','0/1').split('/'));assert 0<=a<b;g=g[a::b];n0=len(g);op=[]
    if ev('SAMPLE'):g=g[np.random.default_rng(3).choice(len(g),int(ev('SAMPLE')),replace=False)]
    mm=m0;tot=small=0;vol=0.;lo,hi,rs=0.,9.,0.;ta=tb=0.
    while len(g):
        op=[]
        for x in g:
            t1=time.time();D=c.model(torch.as_tensor((x+.5)/mm@ib,dtype=torch.float64,device=dev),E0,mb,it);w=D['w'].cpu();t2=time.time();ok,n,f=boxes(D,u/2/mm);t3=time.time();ta+=t2-t1;tb+=t3-t2;tot+=1;small+=n;w=w.numpy();lo,hi,rs=max([lo,*w[w<D['w0']]]),min([hi,*w[w>D['w0']]]),max(rs,D['r'])
            if ev('VERB'):print(x,mm,'m',D['m'],'Dl %.4f r %.1e chk %.1e gap at centre %.2e'%(D['Dl'],D['r'],D['chk'],abs(w-D['w0']).min()),'ok',ok,'boxes',n,'finest',f,'%.1f %.1f s'%(t2-t1,t3-t2),flush=True)
            if ok:vol+=1/mm**3
            else:op.append(x)
        print(f'cubes of side 1/{mm}: {len(g)} of {full}, open {len(op)}; edges E {lo**2:.6f} {hi**2:.6f}, gap {100*(hi**2-lo**2)/E0:.4f} %; residual {rs:.1e}; volume {vol:.4f}; {tot} centres, {small} boxes, model {ta:.0f}s boxes {tb:.0f}s',flush=True)
        if not op or mm>=2**ML:break
        g=dom((2*np.array(op)[:,None]+np.stack(np.meshgrid([0,1],[0,1],[0,1],indexing='ij'),-1).reshape(-1,3)[None]).reshape(-1,3));mm*=2
    smp=int(ev('SAMPLE','0'));done=not op and not smp;print(('SAMPLE PASSED, %d cubes only'%smp if smp else 'COVERED' if b==1 else f'PART {a}/{b} COVERED') if not op else 'OPEN %d'%len(op),flush=True)
    json.dump(dict(sample=smp,M0=m0,first=n0,full=full,key=c.key,part=f'{a}/{b}',volume=vol,tag=l['tag'],n=c.nn,R=l['R'],cut=float(cut),waves=c.Nw,E0=E0,eta=c.L**2,levels=mb,points=tot,small=small,finest=mm,margin=0.,residual=rs,lo=lo**2,hi=hi**2,done=done,seconds=time.time()-t0,y=l['y']),open(OUT,'w'))
if __name__=='__main__':main()
