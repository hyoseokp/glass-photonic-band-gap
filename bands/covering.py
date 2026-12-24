"""Covering of the Brillouin zone with a small model around every centre: no Bloch vector of the whole zone has a frequency at w0, for the plane-wave model with one fixed set of plane waves.
The frequencies are the positive eigenvalues of D(k) = [[0, A^+], [A, 0]], A = eta^(1/2) i(k+G) x, and D(k+q) - D(k) is linear in q with norm <= L |q|, L = |eta|^(1/2).
(The levels in the window are counted at every centre by the law of inertia, so that none is missed; the norm of eta comes from Lanczos steps)
P = the M levels nearest to w0 at the centre of a cube. Inside P the matrix w + q.V is known; all other levels are at least Delta away from w0, so they shift the levels of P by at most t = e^2/(Delta - e), e = L |q| + residual (Schur complement).
A cube is done when w + q.V - w0 has no eigenvalue within t of zero for every q of the cube; this is checked on a mesh of small cubes with the bound |n.V| for the slope. Cubes that fail are cut into eight.
python covering.py FILE LINE|fX OUT.json CUT [W0^2] [MAXLEVEL]     M = 160 levels, M0 = 16 cubes per axis at the start, PART = i/m, all visible GPUs and NC processes (0: none), or DEV=cpu with TH threads: covering.sh. SAMPLE=1: only finds W0^2 and writes it to OUT"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]=os.environ.get('TH','1')
from cover_base import *
import multiprocessing as mp
def neg(H,E,p,l):
    """number of eigenvalues of H below E from Schur complements (law of inertia). Order of H: the p kept states, l low plane waves, the high ones. The Cholesky factors exist only if all l low states are below E and the high ones above, else this stops with an error"""
    H=H-E*torch.eye(len(H),dtype=H.dtype,device=H.device);V=H[p:,:p];A=H[p+l:,p+l:]
    if l:C=H[p+l:,p:p+l];L=torch.linalg.cholesky(-H[p:p+l,p:p+l]);T=lambda x:torch.cholesky_solve(x,L);A=A+C@T(C.mH);b=V[l:]+C@T(V[:l])
    else:b=V
    X=torch.cholesky_solve(b,torch.linalg.cholesky((A+A.mH)/2))
    if l:X=torch.cat([-T(V[:l]-C.mH@X),X])
    K=H[:p,:p]-V.mH@X;return l+int((torch.linalg.eigvalsh((K+K.mH)/2)<0).sum())
class Near(Fixed):
    def eta(s,th):
        """as before, with the norm of eta from 120 Lanczos steps with full orthogonalisation (power iteration stays below the norm)"""
        super().eta(th);v=torch.randn(3,s.Nw,dtype=s.c,device=s.dev);v=v/v.norm();Q=[v];al=[];be=[]
        for _ in range(int(os.environ.get('LZ','120'))):
            x=torch.einsum('abij,bj->ai',s.e,Q[-1]);al.append(float((Q[-1].conj()*x).sum().real));B=torch.stack(Q).reshape(len(Q),-1)
            for _ in (0,1):x=x-(B.T@(B.conj()@x.reshape(-1))).reshape(x.shape)
            be.append(float(x.norm()));
            if be[-1]<1e-5:break
            Q.append(x/be[-1])
        T=np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1);w,z=np.linalg.eigh(T);s.nrm=(float(w[-1]),be[len(al)-1]*abs(z[-1,-1]));s.L=(w[-1]+s.nrm[1])**.5*1.002
    def block(s,k,E0,m,guard,it):
        """m levels nearest to w0 by number (m/2 below, m/2 above): frequencies, slope matrices (3,m,m), norm of the residual, levels below w0 as expected"""
        q=(k+s.gfix)@s.B;o=(q**2).sum(-1).sort(stable=True)[1];o=torch.cat([o[s.pa:s.pb],o[:s.pa],o[s.pb:]]);q=q[o];h,U=s.basis(q[None]);h,U=h[0],U[0];N=s.Nw;p=2*(s.pb-s.pa);H=0
        for a in range(3):
            for b in range(3):H=H+U[a][:,None]*U[b][None]*s.e[a,b][o[:,None],o[None]].repeat_interleave(2,0).repeat_interleave(2,1)
        H=(H+H.mH)/2;V=H[p:,:p];F=torch.eye(2*N-p,dtype=H.dtype,device=s.dev)*E0-H[p:,p:];LU=torch.linalg.lu_factor(F);S=torch.linalg.lu_solve(*LU,V);K=H[:p,:p]+V.mH@S;x,Z=torch.linalg.eigh((K+K.mH)/2);c=s.nn-2*s.pa;g=(m+guard)//2;ok=bool(x[c-1]<E0<x[c]);assert 0<=c-g and c+g<=p,(c,g,p);Y=Z[:,c-g:c+g];Y=torch.cat([Y,S@Y])
        for i in range(it+1):
            Y=torch.linalg.qr(Y)[0];W=H@Y;t,C=torch.linalg.eigh((lambda T:(T+T.mH)/2)(Y.mH@W));Y,W=Y@C,W@C
            if i<it:y,f=Y[:p],Y[p:];a=Z@((Z.mH@(y+S.mH@f))/(x-E0)[:,None]);Y=torch.cat([a,S@a-torch.linalg.lu_solve(*LU,f)])
        ok=ok and int((t<E0).sum())==g;j=slice(guard//2,guard//2+m);t,Y,W=t[j],Y[:,j],W[:,j];w=t.clamp_min(0)**.5;
        w0=E0**.5;d=(w-w0).abs().sort()[0];d=d[d<=min(w0-float(w[0]),float(w[-1])-w0)+1e-9];z=d[-12:];i=int((z[1:]-z[:-1]).argmax());i+=len(d)-len(z);s.dl=float(d[i]+d[i+1])/2;# end of the window: middle of the widest spacing among the last levels
        lo=neg(H,(w0-s.dl)**2,p,2*s.pa);hi=neg(H,(w0+s.dl)**2,p,2*s.pa);ok=ok and hi-lo==i+1 and lo+int(((w<w0)&(w>w0-s.dl)).sum())==s.nn;s.cnt=(lo,hi,i+1,float(d[i+1]-d[i]))
        r=float(torch.linalg.matrix_norm((W-Y*t)/w/2**.5,2));v=lambda B:torch.stack([(B[a][:,None]*Y).view(N,2,m).sum(1) for a in range(3)])
        cu,hh=v(U.to(H.dtype)),v(h.to(H.dtype));u=torch.argsort(o);cu,hh=cu[:,u],hh[:,u];X=torch.einsum('abij,bjm->aim',s.e,cu).conj()/w;d=lambda a,b:X[a].T@hh[b];A=torch.stack([d(2,1)-d(1,2),d(0,2)-d(2,0),d(1,0)-d(0,1)]);return w.double(),((A+A.mH)/2).to(torch.complex128),r,ok                # X^+ (e x h) = e.(h x X^+)
def cover(a):
    """checks one cube of half side hs: returns done, smallest margin, small cubes used"""
    w,V,r,w0,L,hs,nmax,dl=a;D=np.diag(w-w0).astype(complex);Lp=min(L,np.linalg.eigvalsh(sum(v@v for v in V))[-1]**.5*1.001);n=2;c=np.stack(np.meshgrid([0,1],[0,1],[0,1],indexing='ij'),-1).reshape(-1,3);tot=0;mm=9.
    while True:
        q=((2*c+1)/n-1)*hs;s=3**.5*hs/n;l=np.linalg.norm(q,axis=1);e=1.001*L*(l+s)+r;e0=1.001*L*l+r;tot+=len(q)
        if e0.max()>=.5*dl:return False,-1.,tot
        x=np.concatenate([abs(np.linalg.eigvalsh(D+np.einsum('ka,aij->kij',b,V))).min(1) for b in np.array_split(q,max(1,len(q)//64))]);t0=e0**2/(dl-e0)+2e-5;t=np.where(e<dl,e**2/np.maximum(dl-e,1e-9),9.)+2e-5;       # 2e-5: rounding (single precision)
        g=x-t-Lp*s
        if (x<=t0).any():return False,float((x-t0).min()),tot
        ok=g>0;mm=min(mm,g[ok].min() if ok.any() else 9.)
        if ok.all():return True,mm,tot
        if n>=nmax:return False,float(g.min()),tot
        c=(2*c[~ok][:,None]+np.stack(np.meshgrid([0,1],[0,1],[0,1],indexing='ij'),-1).reshape(-1,3)[None]).reshape(-1,3);n*=2
def main():
    ev=os.environ.get;F,Lx,OUT,cut=sys.argv[1:5];l=[json.loads(x) for x in open(F) if x[:1]=='{'];l=max(l,key=lambda x:x['g']) if Lx[0]=='f' else l[int(Lx)];y=np.array(l['y']);n,R=l['n'],l['R'];assert l['lat']=='bcc';E0=float(sys.argv[5]) if len(sys.argv)>5 and float(sys.argv[5])>0 else l['E'];ML=int(sys.argv[6]) if len(sys.argv)>6 else 9
    dev=['cpu'] if ev('DEV')=='cpu' else [f'cuda:{i}' for i in range(torch.cuda.device_count())];gm=float(l.get('gm') or (1.06 if n>60 else 1.25 if n>20 else 1.6));t0=time.time();ib=np.linalg.inv(1-np.eye(3));three=l.get('sg','')=='R';C=[]
    for d in dev:c=Near('bcc',n,l['mode'],cq=float(cut),gm=gm,pw=tuple(float(v) for v in ev('PW','.5,1.6').split(',')),dev=d,single=ev('DP','')!='1');c.fix(np.full(3,.5)@ib);c.eta(c.eh(y,R));C.append(c)
    c=C[0];ks=torch.as_tensor(np.random.default_rng(1).random((int(ev('NS','600')),3))@ib,device=c.dev,dtype=torch.float64)
    for _ in range(2 if len(sys.argv)<6 or float(sys.argv[5])<=0 else 0):w=torch.cat([c.near(q,E0) for q in ks.split(4)]).cpu().numpy();E0=float(w[:,0].max()+w[:,1].min())/2;print('sample of %d points: edges E %.5f %.5f, w0^2 = %.5f'%(len(ks),w[:,0].max(),w[:,1].min(),E0),f'{time.time()-t0:.0f}s',flush=True)
    if ev('SAMPLE'):open(OUT,'w').write('%.6f'%E0);return
    m=min(int(ev('M','160')),2*(min(c.nn-2*c.pa,2*c.pb-c.nn)-4)//4*2);gd=min(int(ev('GD','32')),2*(min(c.nn-2*c.pa,2*c.pb-c.nn)-m//2)//2*2);it=int(ev('IT','2'));u=float(np.linalg.norm(c.b[0])/2**.5);L=c.L;w0=E0**.5
    print(l['tag'],'n',n,'index %.4f'%R**.5,'waves',c.Nw,'cut',cut,'kept',c.pb-c.pa,'levels in the small model',m,'guard',gd,'| norm of eta %.5f +- %.0e'%c.nrm,'| 2 pi / a = %.4f k_n, |eta| = %.4f, E0 %.5f'%(u,L*L,E0),f'{time.time()-t0:.0f}s',flush=True)
    m0=int(ev('M0','16'));g=np.stack(np.meshgrid(*[np.arange(m0)]*3,indexing='ij'),-1).reshape(-1,3);tot=small=0;vol=0.;lo,hi,mar,rs=0.,9.,9.,0.;mm=m0;dom=lambda g:g[(g[:,0]+1>g[:,1])&(g[:,0]+1>g[:,2])] if three else g;g=dom(g);a,b=(int(v) for v in ev('PART','0/1').split('/'));g=g[a::b];nc=int(ev('NC','4'));pool=mp.get_context('fork' if sys.platform!='win32' else 'spawn').Pool(nc) if nc else None
    while len(g):
        K=torch.as_tensor((g+.5)/mm@ib,dtype=torch.float64);res=[None]*len(g);Q=queue.Queue();[Q.put(i) for i in range(len(g))];er=[];X=np.zeros((len(g),3))
        def work(c):
            try:
                while True:
                    try:i=Q.get_nowait()
                    except queue.Empty:return
                    w,V,r,ok=c.block(K[i].to(c.dev),E0,m,gd,it);w=w.cpu().numpy();X[i]=w[m//2-1],w[m//2],r
                    if not ok:raise RuntimeError('levels missing or crossing w0 at k %s: counts %s'%(((g[i]+.5)/mm).tolist(),c.cnt))
                    z=(w,V.cpu().numpy(),r*1.01,w0,L,u/2/mm,int(ev('NMAX','16')),c.dl*.99999);res[i]=pool.apply_async(cover,(z,)) if pool else cover(z)
            except Exception as e:er.append(e)
        T=[threading.Thread(target=work,args=(c,)) for c in C];[t.start() for t in T];[t.join() for t in T]
        if er:raise er[0]
        r=[x.get() if pool else x for x in res];ok=np.array([x[0] for x in r]);small+=sum(x[2] for x in r);mar=min([mar]+[x[1] for x in r if x[0]]);lo,hi,rs=max(lo,X[:,0].max()),min(hi,X[:,1].min()),max(rs,X[:,2].max());tot+=len(g);vol+=ok.sum()/mm**3
        print(f'cubes of side 1/{mm}: {len(g)}, done {ok.sum()}, radius {L*u*3**.5/2/mm:.2e} k_n; edges at the centres E {lo**2:.6f} {hi**2:.6f}, gap {100*(hi**2-lo**2)/E0:.4f} %; residual up to {rs:.1e}, smallest margin {mar:.1e}; volume done {vol:.4f}; {tot} points, {small} small cubes, {time.time()-t0:.0f}s',flush=True)
        if ok.all():print(f'COVERED: no frequency at w0 = {w0:.6f} for any Bloch vector, {tot} points, cut {cut}, {c.Nw} waves');break
        if mm>=2**ML:print('STOPPED at the finest level,',(~ok).sum(),'cubes open');break
        q=g[~ok];g=dom((2*q[:,None]+np.stack(np.meshgrid([0,1],[0,1],[0,1],indexing='ij'),-1).reshape(-1,3)[None]).reshape(-1,3));mm*=2
    json.dump(dict(part=f'{a}/{b}',volume=vol,tag=l['tag'],n=n,R=R,cut=float(cut),waves=c.Nw,E0=E0,eta=L*L,levels=m,points=tot,small=small,finest=mm,margin=float(mar),residual=float(rs),lo=lo**2,hi=hi**2,done=bool(ok.all()),seconds=time.time()-t0,y=l['y']),open(OUT,'w'))
if __name__=='__main__':main()
