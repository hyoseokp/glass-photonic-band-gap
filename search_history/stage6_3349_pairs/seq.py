"""Gap maximisation by a sequence of small matrix models. At every k-point near the gap the 2 nb bands around it and ALL their first derivatives (Hermitian matrices, one per design variable) are kept,
H_k(z) = diag(w) + sum_d z_d B_kd, so the crossing bands are treated exactly. The gap of this model is maximised inside a trust region (cheap: small eigenproblems only), then the true bands are recomputed.
z = (d y0, d amplitudes, d R). The ratio R follows the line of a small fixed gap downwards.
python seq.py OUT.jsonl MINUTES LAT N P1 SEED START R0    (starts, output and environment as in ho.py; NB bands on each side, NA k-points in the model)"""
from ff import *
class Model:
    def __init__(s,C,y,R,K,E0,nb):
        """y with |y[1:]| = 1"""
        no=min(C.nn,max(nb,int(os.environ.get('NBO','0')))) if os.environ.get('KP','') and isinstance(C,FF) and C.p==2 else nb;s.off_=no-nb;s.C,s.y,s.R,s.nb,s.m=C,y,R,no,2*no;s.Kr=np.asarray(K);s.co=None;dev=C.dev;eh=C.eh(y,R);p,g=C.level(torch.as_tensor(y,device=dev,dtype=torch.float64));u=p/g;th=(.5*(1+torch.erf(u/(2**.5*C.w)))).float();W=((R-1)*torch.exp(-u*u/(2*C.w**2))/((2*np.pi)**.5*C.w*g)).float();M=C.M;D=C.D.view(M,M,M).float();m=2*nb;ff=isinstance(C,FF);nc=15 if ff else 3;tD=torch.fft.ifftn(torch.fft.fftn(th)*D).real
        s.i,s.j=torch.triu_indices(m,m,device=dev);np_=len(s.i);ks=torch.as_tensor(K,device=dev,dtype=torch.float64);s.Q=None
        if C.sym:
            if not hasattr(C.sym,'Qb'):C.sym.Qb=C.sym.basis()
            s.Q=torch.as_tensor(C.sym.Qb,device=dev,dtype=torch.complex64)
        s.nz=1+s.Q.shape[1] if C.sym else C.np;s.B=torch.empty(len(K),np_,s.nz+1,dtype=torch.complex64,device=dev);s.w=torch.empty(len(K),s.m,dtype=torch.float64,device=dev);z0=0;ax=(1,2,3);nk=max(1,int(float(os.environ.get('MEMF','6e9' if dev!='cpu' else '1e9'))/(8*M**3*(nc*m+(8 if ff else 4)*np_))));
        for q in ks.split(C.chunk()):
            w,d,G=C.solve(eh,q,E0,no,fields=True) if ff else C.solve(eh,q,E0,nb);d=d[:,s.off_:s.off_+m];s.w[z0:z0+len(q)]=w.double();s.kp=ff and C.p==2 and os.environ.get('KP','')!=''
            if s.kp:s.V=torch.cat([s.V,C.vm]) if z0 else C.vm
            ix=((G%M)*C.S).sum(-1)
            for a in range(0,len(q),nk):
                e=d[a:a+nk].to(torch.complex64);n=len(e);Z=torch.zeros(n*m,nc,M**3,dtype=torch.complex64,device=dev);Z.scatter_(2,ix[a:a+nk][:,None,None].expand(-1,m,nc,-1).reshape(n*m,nc,-1),e.reshape(n*m,nc,-1));Z=torch.fft.ifftn(Z.view(n*m,nc,M,M,M),dim=(2,3,4),norm='forward').view(n,m,nc,M,M,M)
                Q=torch.zeros(n,np_,M,M,M,dtype=torch.complex64,device=dev)
                if ff:
                    S=torch.zeros_like(Q)                                                    # normal part, weight 1/R (1/R^2 for the derivative with respect to R)
                    for c in range(3):Q+=.5*(Z[:,s.i,c].conj()*Z[:,s.j,c+3]+Z[:,s.i,c+3].conj()*Z[:,s.j,c]);S+=.5*(Z[:,s.i,c+6].conj()*Z[:,s.j,c+9]+Z[:,s.i,c+9].conj()*Z[:,s.j,c+6])
                    bR=-((Q+S/R**2)*tD).mean((2,3,4));Q+=S/R;del S                           # and the change of the normals: weight of d grad g, one component after the other
                    if z0+a==0:gv=C.grad_g(y);fn,f1=[v.float() for v in C.normal(gv)];gv=gv.float();qg=torch.as_tensor(C.G@C.b,device=dev,dtype=torch.float32)*2j*np.pi
                    cv=(Z[:,:,6:9]*gv).sum(2);ev=(Z[:,:,12:15]*gv).sum(2);T=(ev[:,s.i].conj()*cv[:,s.j]+cv[:,s.i].conj()*ev[:,s.j])*f1;NP=NN=0
                    for c in range(3):
                        X=T*gv[c];X+=.5*fn*(Z[:,s.i,12+c].conj()*cv[:,s.j]+ev[:,s.i].conj()*Z[:,s.j,6+c]+Z[:,s.i,6+c].conj()*ev[:,s.j]+cv[:,s.i].conj()*Z[:,s.j,12+c]);X=torch.fft.fftn(X,dim=(2,3,4),norm='forward').view(n,np_,-1);NP=NP-qg[:,c]*X[...,C.ip];NN=NN+qg[:,c]*X[...,C.im]
                    del cv,ev,T,X
                else:
                    for c in range(3):Q+=Z[:,s.i,c].conj()*Z[:,s.j,c]
                    bR=-(Q*tD).mean((2,3,4))
                del Z;Q=torch.fft.ifftn(torch.fft.fftn(Q,dim=(2,3,4))*D,dim=(2,3,4));F=torch.fft.fftn(Q*W,dim=(2,3,4),norm='forward').view(n,np_,-1);del Q;P,N=F[...,C.ip],F[...,C.im]
                if ff:P,N=P-NP,N-NN
                b=s.B[z0+a:z0+a+n];b[...,0]=-F[...,0]
                if s.Q is not None:b[...,1:-1]=torch.cat([-(P+N)/2**.5,1j*(N-P)/2**.5],-1)@s.Q
                else:
                    b[...,1:1+C.P]=-(P+N)/2**.5
                    if not C.real:b[...,1+C.P:-1]=1j*(N-P)/2**.5
                b[...,-1]=bR;del F,P,N
            z0+=len(q)
        s.v=torch.as_tensor(y[1:] if s.Q is None else C.sym.Qb.T@y[1:],device=dev,dtype=torch.float64);s.f=torch.where(s.i==s.j,1.,2.);s.i,s.j=s.i+s.off_,s.j+s.off_
        if s.kp:                                                                             # every k-point stands for a small ball around it: radius = KP x energy range of the bands kept / speed
            e=float(E0);s.ib=np.linalg.inv(C.b);s.K0=np.asarray(K);s.rho=float(os.environ['KP'])*torch.minimum(e-s.w[:,0],s.w[:,-1]-e).clamp_min(0)/torch.diagonal(s.V,dim1=2,dim2=3).real.norm(dim=1).max(1)[0].clamp_min(.3)
            o=[[0,0,0]]+[[a*t if i==j else 0 for i in range(3)] for j in range(3) for t in (1,-1) for a in (1,)]+[[a/3**.5,b/3**.5,c/3**.5] for a in (1,-1) for b in (1,-1) for c in (1,-1)];s.off=.7*torch.tensor(o,dtype=torch.float64,device=dev)
    # three hooks for several GPUs
    def mx(s,*a):return [float(x) for x in a]
    def sm(s,x):return x
    def al(s,a):return a
    def at(s,H,i,x):return H[i]+torch.einsum('pa,paij->pij',x.to(torch.complex128),s.V[i])
    def scan(s,z,it=8):
        """the worst point of either edge in every ball, in the model with the structure z"""
        H=s.ham(z);n=len(H);a=torch.arange(n,device=H.device);O=s.off;x=(O[None]*s.rho[:,None,None]).reshape(-1,3);w=torch.linalg.eigvalsh(s.at(H,a.repeat_interleave(len(O)),x)).view(n,len(O),s.m);x=x.view(n,len(O),3);X=[]
        for b,sg in ((s.nb-1,1),(s.nb,-1)):
            v,i=(sg*w[...,b]).max(1);p=x[a,i];h=.3*s.rho;v=v-1;q=p.clone()                    # the first pass only finds the slope
            for k in range(it+1):
                e,U=torch.linalg.eigh(s.at(H,a,q));u=U[:,:,b];gq=sg*torch.einsum('ni,naij,nj->na',u.conj(),s.V,u).real;e=sg*e[:,b];up=e>v
                if k:h=torch.where(up,1.4*h,.4*h);g=torch.where(up[:,None],gq,g)
                else:g=gq
                v=torch.where(up,e,v);p=torch.where(up[:,None],q,p);q=p+h[:,None]*g/g.norm(dim=1,keepdim=True).clamp_min(1e-12);r=q.norm(dim=1);q=q*(s.rho/r.clamp_min(1e-12)).clamp_max(1.)[:,None]
            X.append(p)
        s.pi,s.pk=a.repeat(2),torch.cat(X)
    def points(s,z):
        """these points (reciprocal coordinates) and the two edge bands there"""
        s.scan(z);w=torch.linalg.eigvalsh(s.at(s.ham(z),s.pi,s.pk))[:,s.nb-1:s.nb+1].cpu().numpy();return s.al(s.K0[s.pi.cpu().numpy()]+s.pk.cpu().numpy()@s.ib),s.al(w)
    def softk(s,z,T):
        w,U=torch.linalg.eigh(s.at(s.ham(z),s.pi,s.pk));L,H=w[:,:s.nb],w[:,s.nb:];a,b=s.mx(L.max(),-H.min());b=-b;T=T*b;p,q=torch.exp((L-a)/T),torch.exp((b-H)/T);A,B=s.sm(torch.stack([p.sum(),q.sum()])).tolist();l,u=a+T*np.log(A),b-T*np.log(B);S=u+l
        o=torch.cat([p/A*(-4*u/S**2),q/B*(4*l/S**2)],1);P=torch.zeros(len(s.B),s.m,s.m,dtype=U.dtype,device=U.device).index_add_(0,s.pi,(U*o[:,None])@U.mH);c=(s.f*P[:,s.i,s.j].conj()).to(torch.complex64);return 2*(u-l)/S,s.sm(torch.einsum('kp,kpd->d',c,s.B).real.double())
    def ham(s,z):
        h=(s.B@z.to(torch.complex64)).to(torch.complex128);H=torch.zeros(len(h),s.m,s.m,dtype=torch.complex128,device=h.device);H[:,s.i,s.j]=h;H[:,s.j,s.i]=h.conj();r=torch.arange(s.m,device=h.device);H[:,r,r]=H[:,r,r].real.to(torch.complex128)+s.w;return H if s.co is None else H+s.co
    def fix(s,z,wt):
        """make the model exact at the step z: wt = true levels there. The constant matrix holds what all other bands and the curvature of the structure add"""
        w,V=torch.linalg.eigh(s.ham(z));c=(V*(torch.as_tensor(wt,device=w.device,dtype=torch.float64)-w)[:,None].to(V.dtype))@V.mH;s.co=c if s.co is None else s.co+c
    def gap(s,z):
        if s.kp:s.scan(z);w=torch.linalg.eigvalsh(s.at(s.ham(z),s.pi,s.pk));l,u=s.mx(w[:,:s.nb].max(),-w[:,s.nb:].min());return 2*(-u-l)/(l-u)
        w=torch.linalg.eigvalsh(s.ham(z));l,u=float(w[:,:s.nb].max()),float(w[:,s.nb:].min());return 2*(u-l)/(u+l)
    def soft(s,z,T):
        """soft relative gap and its gradient with respect to z"""
        w,V=torch.linalg.eigh(s.ham(z));L,H=w[:,:s.nb],w[:,s.nb:];T=T*float(H.min());l=T*torch.logsumexp((L/T).reshape(-1),0);u=-T*torch.logsumexp((-H/T).reshape(-1),0);S=u+l;pl=torch.softmax((L/T).reshape(-1),0).view_as(L);pu=torch.softmax((-H/T).reshape(-1),0).view_as(H)
        o=torch.cat([pl*(-4*u/S**2),pu*(4*l/S**2)],1);P=(V*o[:,None])@V.mH;c=(s.f*P[:,s.i,s.j].conj()).to(torch.complex64);return float(2*(u-l)/S),torch.einsum('kp,kpd->d',c,s.B).real.double()
    def levels(s,z):
        """the two edge bands at every k-point"""
        w=s.w if z is None else torch.linalg.eigvalsh(s.ham(z));return w[:,s.nb-1:s.nb+1].cpu().numpy()
    def tang(s,g):
        g=g.clone();a=g[1:-1];g[1:-1]=a-s.v*(s.v@a);return g
    def wide(s,z):
        """step in the full set of variables"""
        z=z.cpu().numpy();return z if s.Q is None else np.r_[z[0],s.C.sym.Qb@z[1:-1],z[-1]]
    def best(s,D,dR=0.,q=None,Ts=(2e-3,7e-4,2.5e-4,1e-4),it=120,ctr=None):
        """maximise the soft gap for |z - ctr| < D at a fixed change dR of the ratio; returns step, model gap, slope with respect to R, the point q"""
        n=s.nz;dev=s.v.device;q=torch.zeros(n,dtype=torch.float64,device=dev) if q is None else q;c0=0. if ctr is None else ctr[:-1].to(dev)
        def full(q):r=(1+q@q)**.5;return torch.cat([c0+D*q/r,torch.tensor([dR],dtype=torch.float64,device=dev)]),r
        def fg(q,T):z,r=full(q);v,g=s.softk(z,T) if s.kp else s.soft(z,T);s.dR=float(g[-1]);g=s.tang(g)[:-1];return -v,-D*(g/r-q*(q@g)/r**3)
        if 'TS' in os.environ:Ts=tuple(float(v) for v in os.environ['TS'].split(','))
        for T in np.repeat(Ts,3) if s.kp else Ts:
            if s.kp:s.scan(full(q)[0]);it=40
            v,g=fg(q,T);S,Y=[],[]
            for _ in range(it):
                d=g.clone();al=[]
                for a,b in zip(S[::-1],Y[::-1]):c=(a@d)/(a@b);al.append(c);d-=c*b
                d*=(S[-1]@Y[-1])/(Y[-1]@Y[-1]) if S else .1*D/(g.norm()*D+1e-30)*(1 if D<1 else 1)
                for a,b,c in zip(S,Y,al[::-1]):d+=(c-(b@d)/(a@b))*a
                m=float(d@g)
                if m<=0:break
                n_=float(d.norm());d*=min(1.,1./n_);m*=min(1.,1./n_);t=1.;ok=False
                for _ in range(12):
                    q2=q-t*d;v2,g2=fg(q2,T)
                    if v2<v-1e-4*t*m:ok=True;break
                    t*=.4
                if not ok:break
                a,b=q2-q,g2-g;dv=v-v2;q,v,g=q2,v2,g2
                if float(a@b)>1e-12*float(a.norm()*b.norm()):S.append(a);Y.append(b);S=S[-25:];Y=Y[-25:]
                if dv<2e-7:break
        z,_=full(q);return s.tang(z),s.gap(s.tang(z)),s.dR,q
def rd(f):
    """records of a file that may still be written"""
    o=[]
    for l in open(f):
        try:o.append(json.loads(l))
        except ValueError:pass
    return o
def thin(K,sep,keep):
    """indices of at most keep points, nearest to the edges first, no two closer than sep (reciprocal coordinates): the model must see the whole zone and not a cloud around the extrema"""
    o=[0];
    for i in range(1,len(K)):
        if near(K[i],K[o]).min()>sep:
            o.append(i)
            if len(o)==keep:break
    return np.array(o)
def zone(C,y,R,nk,E0,old,seed,keep,shift=True,m=20,rnd=100,it=6):
    """true edges over the whole zone: shifted meshes, random points, the working set, ascent from the m best separate points of either edge. Returns gap, mid energy and the points nearest to the edges, nearest first"""
    eh=C.eh(y,R);h0=1/max(nk);K=C.mesh(nk,rnd,seed);AP=float(os.environ.get('AP','.7'))       # AP: distance between the starts of two ascents, in mesh widths
    if shift:K=K+(np.random.default_rng(seed).random(3)-.5)*h0
    if C.sym:K=C.sym.irr(K)
    K=np.vstack([old,K])
    for _ in range(3):
        w=C.bands(eh,K,E0);e=(w[:,0].max()+w[:,1].min())/2;ok=abs(e-E0)<.006*E0;E0=e
        if ok:break
    P=[];sd=[]
    for b,sg in ((0,1),(1,-1)):
        p=[]
        for i in np.argsort(-sg*w[:,b])[:60*m]:
            if not p or near(K[i],np.array(p)).min()>AP*h0:p.append(K[i])
            if len(p)==m:break
        P+=p;sd+=[b]*len(p)
    P,sd=np.array(P),np.array(sd);sg=1-2*sd;r=np.arange(len(P));wP,g=C.bands(eh,P,E0,1,True);v=sg*wP[r,sd];g=sg[:,None]*g[r,sd];h=np.full(len(P),.25*h0)*np.linalg.norm(C.b,axis=1).mean();ib=np.linalg.inv(C.b)
    for _ in range(it):
        Q=P+(h/np.linalg.norm(g,axis=1).clip(1e-12))[:,None]*g@ib;w2,g2=C.bands(eh,Q,E0,1,True);v2=sg*w2[r,sd];up=v2>v;P[up],v[up],g[up],wP[up]=Q[up],v2[up],(sg[:,None]*g2[r,sd])[up],w2[up];h=np.where(up,1.5*h,.35*h)
    if C.sym:P=C.sym.irr(P)
    K=np.vstack([P,K]);w=np.vstack([wP,w]);l,u=w[:,0].max(),w[:,1].min();d=np.minimum(l-w[:,0],w[:,1]-u);o=np.argsort(d,kind='stable');K,d=K[o],d[o];o=thin(K,float(os.environ.get('SEP','.02'))*(C.n/136)**(1/3),keep);return 2*(u-l)/(u+l),(u+l)/2,K[o],d[o]
def follow(C,y,R,NK,OUT,END,tag,nb=6,na=600,D=.05,aim=float(os.environ.get('AIM','.003')),K=None,log=print,Rmin=1.05,stop=None,maxit=10**6,fix=os.environ.get('FIX','')=='1',nsub=int(os.environ.get('NSUB','2')),up=5):
    """one design along the line gap = aim: R falls when the model promises more and rises when it promises less (fix: R stays, the gap is maximised). Returns the best design with an open gap and the last state (y, R, gap, E, K, expected ratio at gap = aim)"""
    t0=time.time();y=y.copy();y[1:]=C.sym.proj(y[1:]) if C.sym else y[1:];y[1:]/=np.linalg.norm(y[1:]);nb=min(nb,C.nn);best=None;K=C.mesh(4) if K is None else np.vstack([C.mesh(4),K]);E=float(C.bands(C.eh(y,R),K[:6],.5,1,full=True).mean());thr=R;SOC=int(os.environ.get('SOC','0'));kw=dict(m=int(os.environ.get('ME','8' if C.n<200 else '24')),rnd=24) if C.sym else dict(m=int(os.environ['ME'])) if 'ME' in os.environ else {};gain=0.;grow=True
    for it in range(maxit):
        t1=time.time();g,E,K,d=zone(C,y,R,NK if C.sym else [NK[it%len(NK)]],E,K,it,int(1.5*na),it%5>0,**kw)
        if g>.3*aim and len(NK)>1 and not C.sym:g,E,K,d=zone(C,y,R,NK,E,K,1000+it,int(1.5*na),True,m=max(30,int(os.environ.get('ME','0'))),rnd=300)  # all meshes before a gap counts
        if g>.3*aim and (best is None or (g>best[2] if fix else R<best[0])):best=(R,y.copy(),g,E,K)
        if it%3==0 or g>.3*aim:open(OUT,'a').write(json.dumps(dict(tag=tag,lat=C.lat,n=C.n,mode=C.mode,sg=os.environ.get('SG',''),R=R,index=R**.5,g=g,E=E,fill=C.fill(y),nk=len(K),t=time.time()-t0,y=[round(float(v),6) for v in y],k=K[:80].round(5).tolist()))+'\n')
        if it and gain>0:                                                                    # share of the gain that points outside the model took away
            grow=gp-g<.35*gain
            if gp-g>.6*gain:D=max(.6*D,.003)
        if time.time()>END:break
        t2=time.time();txt='';ok=False;R0,g0=R,g;Ka=K[:na];gain=0.
        for sub in range(nsub):                                                              # several matrix models between two searches
            Mo=Model(C,y,R,Ka,E,nb);q=None
            if sub:w=Mo.points(torch.zeros(Mo.nz+1,dtype=torch.float64,device=Mo.v.device))[1] if Mo.kp else Mo.levels(None);l,u=w[:,0].max(),w[:,1].min();g,E=2*(u-l)/(u+l),(u+l)/2
            for tr in range(5):
                z,gm,sl,q=Mo.best(D,0.,q);dR=0.
                if sl>0 and not fix:
                    if gm>aim:dR=-min(.06*(R-1),.8*(gm-aim)/sl)                              # room for a smaller ratio
                    elif it>=up:dR=min(.03*(R-1),(aim-gm)/sl)                                # aim out of reach at this ratio
                    if dR:z,gm,sl,q=Mo.best(D,dR,q)
                edge=lambda w:(w[:,0].max(),w[:,1].min());hard=lambda w:np.argsort(np.minimum(edge(w)[0]-w[:,0],w[:,1]-edge(w)[1]))[:max(100,na//4)];rel=lambda w:2*(edge(w)[1]-edge(w)[0])/sum(edge(w))
                if Mo.kp:kk,w=Mo.points(z)
                else:w=Mo.levels(z)
                o=hard(w);e=sum(edge(w))/2;b0=gt=g;Kt=(kk if Mo.kp else Ka)[o];zz=Mo.wide(z);y2=y+zz[:-1];y2[1:]/=np.linalg.norm(y2[1:]);R2=max(Rmin,R+dR)
                if dR and Mo.kp:z0=torch.zeros_like(z);z0[-1]=dR;k0,w=Mo.points(z0);b0=rel(w);Kt=np.vstack([Kt,k0[hard(w)]]);gt=rel(C.bands(C.eh(y,R2),Kt,e))
                elif dR:z0=torch.zeros_like(z);z0[-1]=dR;w=Mo.levels(z0);b0=rel(w);o=np.union1d(o,hard(w));gt=rel(C.bands(C.eh(y,R2),Ka[o],e));Kt=Ka[o]    # the new ratio with the old structure: the step is judged by what it adds to this
                if not SOC:w=C.bands(C.eh(y2,R2),Kt,e);g2=rel(w);e2=sum(edge(w))/2
                else:                                                                        # second-order correction: true levels at the end of the step, model made exact there, optimised again around it
                    cut=lambda W:W[:,nb-1:nb+1];W=C.bands(C.eh(y2,R2),Ka,e,nb);g2=rel(cut(W));e2=sum(edge(cut(W)))/2;rad=.7*D;g1=g2;rj=0
                    for j in range(SOC):
                        Mo.fix(z,W);z3,_,_,_=Mo.best(rad,dR,None,Ts=(7e-4,2.5e-4,1e-4),ctr=z);zz3=Mo.wide(z3);y3=y+zz3[:-1];y3[1:]/=np.linalg.norm(y3[1:]);W3=C.bands(C.eh(y3,R2),Ka,e2,nb);g3=rel(cut(W3))
                        if g3>g2:z,zz,y2,W,g2=z3,zz3,y3,W3,g3;e2=sum(edge(cut(W)))/2;rad*=.7
                        else:
                            Mo.co=None;rad*=.3;rj+=1                                         # back to the best point with a smaller region
                            if rj>1:break
                    Mo.co=None;txt+=f' ({100*g1:+.3f})'
                pr=gm-b0;tr_=g2-gt;ok=tr_>.15*pr and tr_>0 or g2>.6*aim and dR<0
                if ok:break
                D*=.4
            if sub==0 and sl>0:thr=R0-(g0-aim)/sl
            st=np.linalg.norm(zz[:-1]);txt+=f' | model {100*gm:+.3f} true {100*g2:+.3f} step {st:.3f} of {D:.3f} R {R2:.4f}';del Mo
            if not ok:break
            if tr_>.7*pr and st>.8*D and grow:D=min(.3,1.5*D)
            elif tr_<.4*pr:D*=.6
            y,R,E=y2,R2,e2;gp=g2;gain+=tr_
            if os.environ.get('KP',''):Kt=C.sym.irr(Kt) if C.sym else Kt;K=np.vstack([Kt,K]);Ka=np.vstack([Kt,Ka])[:na+len(Kt)]
        t3=time.time();log(f'{tag} it {it} R {R0:.4f} index {R0**.5:.4f} gap {100*g0:+.3f} expected index {max(thr,1)**.5:.4f} k {len(K)} range {100*d[-1]/E:.2f} %{txt} times {t3-t0:.0f}: {t2-t1:.0f}, {t3-t2:.0f}s',flush=True)
        if not ok and D<1e-4 or stop and stop(it,thr):break
    log(f'RESULT {tag} n {C.n} smallest ratio with an open gap {best[0] if best else None} index {best[0]**.5 if best else None} gap {100*best[2] if best else None} % fill {C.fill(best[1]) if best else None}',flush=True);return best,(y,R,g,E,K,thr)
def test(dev='cuda'):
    """first derivatives of the matrix model against true band shifts"""
    C=(FF if os.environ.get('FF','')=='1' else Crystal)(*(('fcc',12,'P1',2.6) if dev=='cpu' else ('fcc',30,'P1',2.2)),gm=1.25,dev=dev,single=False);rng=np.random.default_rng(1);m=C.gq/2;z=rng.standard_normal(C.np-1)*np.resize(np.exp(-.5*((m-.96)/.06)**2),C.np-1);y=np.r_[-.35,z/np.linalg.norm(z)];K=rng.random((6,3))-.5;E=float(C.bands(C.eh(y,3.),K,.5,1,full=True).mean());Mo=Model(C,y,3.,K,E,5);u=rng.standard_normal(C.np+1);u[-1]=float(os.environ.get('UR','.3'));u[1:-1]-=y[1:]*(y[1:]@u[1:-1]);u/=np.linalg.norm(u)
    for h in (1e-2,3e-3,1e-3):
        yy=y+h*u[:-1];a=C.bands(C.eh(yy,3+h*u[-1]),K,E,5,full=True);b=C.bands(C.eh(y,3.),K,E,5,full=True);c=torch.linalg.eigvalsh(Mo.ham(torch.as_tensor(h*u,device=dev))).cpu().numpy();print(h,'largest shift',abs(a-b).max(),'model error',abs(a-c).max(),'base',abs(b-Mo.w.cpu().numpy()).max(),flush=True)
    z=torch.as_tensor(1e-2*u,device=dev);v,g=Mo.soft(z,1e-3);e=torch.as_tensor(rng.standard_normal(C.np+1),device=dev);print('gradient',float(g@e),(Mo.soft(z+1e-5*e,1e-3)[0]-Mo.soft(z-1e-5*e,1e-3)[0])/2e-5)
if __name__=='__main__':
    if sys.argv[1]=='test':torch.set_grad_enabled(False);test(sys.argv[2] if len(sys.argv)>2 else 'cuda');sys.exit()
    a=sys.argv;OUT,MIN,lat,n,mode,seed,start,R0=a[1],float(a[2]),a[3],int(a[4]),a[5],int(a[6]),a[7],float(a[8]);t00=time.time();END=t00+60*MIN;env=os.environ.get;dev=env('DEV','cuda');FX=env('FIX','')=='1';bt=lambda a,b:a if b is None or a is not None and (a[2]>b[2] if FX else a[0]<b[0]) else b;torch.set_num_threads(int(env('NT','8')));torch.backends.cuda.matmul.allow_tf32=False;torch.set_grad_enabled(False)
    pw=tuple(float(v) for v in env('PW','.62,1.42').split(','));C=(FF if env('FF','')=='1' else Crystal)(lat,n,mode,pw=pw,cq=float(env('CQ','2' if n>60 else '2.2' if n>20 else '2.8' if n>4 else '4.5')),gm=float(env('GM',str(1.06 if n>60 else 1.25 if n>20 else 1.6))),dev=dev);SG=env('SG','');C.sym=Sym(C,SG) if SG else None;C.pw_=pw
    NK=[int(v) for v in env('NK','6,9' if n<200 else '4,6' if n<400 else '3,5').split(',')];nb=int(env('NB','6' if n<200 else '8'));na=int(env('NA','1000' if n>60 else '600'));rng=np.random.default_rng(seed);Y=[];tag=f'{lat}{n}_{SG or mode}_seq-{start.split(chr(58))[0]}_s{seed}'
    if start.startswith('file'):                                                              # file:PATTERN[:gap], best designs of earlier runs on the same crystal
        import glob;q=start.split(':');gm=float(q[2]) if len(q)>2 else .0015
        for f in sorted(glob.glob(q[1])):
            L=[l for l in rd(f) if l.get('n')==n and l.get('lat')==lat and l.get('mode')==mode and l['g']>gm and 'y' in l and (not SG or l.get('sg')==SG)]
            if L:Y.append(min(L,key=lambda l:l['R']-l['g']/.06))                              # lowest expected ratio at gap 0
        Y.sort(key=lambda l:l['R']-l['g']/.06);Y=[(np.array(l['y']),R0 if FX else 1+(l['R']-1)*1.02,np.array(l['k']) if 'k' in l else None) for l in Y[seed::int(env('OF','1'))]]
        j=float(env('JIT','0'))                                                               # small random change of a start, breaks a symmetry that is no longer imposed
        if j:
            for y,_,_ in Y:z=rng.standard_normal(len(y)-1)*(abs(y[1:])+.5/len(y)**.5);y[1:]+=j*z/np.linalg.norm(z)
    elif start.startswith('lift'):                                                            # lift:PATTERN:n:p,q,r:P,Q,R
        import glob;_,pat,n1,s,t=start.split(':');q=[]
        for f in sorted(glob.glob(pat)):
            L=[l for l in rd(f) if l.get('n')==int(n1) and l['g']>0 and 'y' in l]
            if L:q.append(min(L,key=lambda l:l['R']))
        q.sort(key=lambda l:l['R']);C1=Crystal(q[0]['lat'],q[0]['n'],q[0]['mode'],cq=1.,dev='cpu')
        for l in q[seed::int(env('OF','4'))]:Y.append((lift(C1,np.array(l['y']),C,*[tuple(map(int,v.split(','))) for v in (s,t)]),R0,None));print('from',l['tag'],'index',l['index'],'gap',l['g'],flush=True)
    sc=start.startswith('sc-');start=start[3*sc:]                                             # sc-TYPE: many starts go through the scalar wave first (half the bands, 8 times cheaper), the best ones go on
    if len(Y)<int(env('NS','6')) and not start.startswith('lift'):                            # own starts; after file: the rest of the NS starts is random
        for q in range(int(env('NS','6'))-len(Y)):
            m=C.gq/2
            if start.startswith('ico'):y=ico(C,tuple(map(int,start[3:].split(','))),(.05,.15,.3)[(seed+q)%3],rng,phases=(seed+q)%2==1)
            else:
                if start=='even':
                    g=C.G@C.b/C.gq[:,None];w=((m>.93)&(m<1.03))*1.;D=np.exp(-(1-np.abs(g@g.T))/.03)
                    for _ in range(200):w=w/(D@w).clip(1e-9)
                    f=2*np.pi*rng.random(C.P);z=np.r_[np.sqrt(w)*np.cos(f),np.sqrt(w)*np.sin(f)]
                else:z=rng.standard_normal(C.np-1)*np.resize(np.exp(-.5*((m-.96)/.06)**2),C.np-1)
                y=np.r_[-.35,z/np.linalg.norm(z)+.05*rng.standard_normal(C.np-1)/C.np**.5]
            Y.append((y,R0,None))
    if sc:                                                                                    # the scalar wave in the same structures: largest gap at the first ratio after a few steps
        S=Crystal(lat,n,mode,pw=C.pw_,cq=float(env('CQS','1.7' if n>60 else '2' if n>4 else '3')),gm=float(env('GM',str(1.06 if n>60 else 1.25 if n>20 else 1.6))),dev=dev,pol=1);S.sym=C.sym;o=[];e=time.time()+60*MIN*float(env('FS','.15'))
        for q,(y,_,_) in enumerate(Y):
            if q and time.time()>e:break
            b,s=follow(S,y,R0,NK,os.devnull,e+300,f'{tag} scalar {q}',min(nb,8),min(na,300),.15,maxit=int(env('SIT','6')),fix=True,log=lambda *a,**k:None);v=b[2] if b else s[2]-1;o.append((v,b[1] if b else s[0]));print(f'{tag} scalar start {q}: gap {100*v:+.2f} % at ratio {R0:.2f}, fill {S.fill(o[-1][1]):.2f}, {time.time()-t00:.0f}s',flush=True)
        o.sort(key=lambda v:-v[0]);Y=[(y,R0,None) for _,y in o[:int(env('KEEP','6'))]];del S
    print(f'{tag}: waves {C.Nw} kept {C.pb-C.pa} parameters {C.np} grid {C.M} k grids {NK} batch {C.chunk()} bands {2*nb} k in model {na}',flush=True);S=[];ref={}
    first=int(env('FIRST','8'));part=float(env('PART','.4'))
    for q,(y,R,K) in enumerate(Y):                                                            # every start: a few steps, given up when it lags behind the best one
        if q and time.time()>t00+part*60*MIN:break
        h=[]
        def stop(it,t):
            h.append(t);return it>=2 and t>1+(ref.get(it,99)-1)*1.12
        b,s=follow(C,y,R,NK,OUT,END,f'{tag}.{q}',nb,na,float(env('D0','.1')),K=K,stop=stop,maxit=first)
        for i,v in enumerate(h):ref[i]=min(ref.get(i,99),v)
        S.append((s[5],q,b,s))
    S.sort(key=lambda v:v[0]);print('expected index of the starts',[(v[1],round(max(v[0],1)**.5,4)) for v in S],flush=True);best=None;i=0
    for v in S:best=bt(v[2],best)
    y,R,g,E,K,_=S[0][3];q=S[0][1]
    while time.time()<END:                                                                    # the best one to the end, then perturbed restarts
        b,s=follow(C,y,R,NK,OUT,END,f'{tag}.{q}{"abcdefghijklmnopqrstuvwxyz"[i%26]}',nb,na,.05 if i==0 else .1,K=K,maxit=int(env('LONG','60')) if i==0 else 25);i+=1
        best=bt(b,best)
        o=best if best else (s[5],s[0],s[2],s[3],s[4])
        z=rng.standard_normal(C.np-1)*(np.abs(o[1][1:])+.5/C.np**.5);z=C.sym.proj(z) if C.sym else z;y=o[1].copy();y[1:]+=float(env('KICK','.15'))*(.4+rng.random())*z/np.linalg.norm(z);R=R0 if FX else 1+(o[0]-1)*1.03;K=o[4]
    print(f'RESULT {tag} lowest index {best[0]**.5 if best else None} gap {100*best[2] if best else None} %',flush=True)
