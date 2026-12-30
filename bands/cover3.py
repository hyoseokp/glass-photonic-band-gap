"""Covering of the Brillouin zone for plane-wave models of any size (operator applied with FFTs, pwfree.py).
M(q) = C(q)^+ eta C(q) + beta (k+G)(k+G)^+ on the outer waves - E0, C(q) = (k0+q+G) x, three components per wave; longitudinal parts decouple (eigenvalue 0 on kept waves, beta |k+G|^2 on outer waves).
E0 is an eigenvalue somewhere in the coarse cube only if M(q) is singular there. Outer waves o: |k+G| >= kap in the whole cube, M_oo >= mu = min(lmin(eta), beta) kap^2 - E0 > 0.
Trial W(q) = [1; -Y(q)], Y = X0 + q.X1:  Schur complement S(q) = W^+ M W - R^+ M_oo^-1 R, R = (M W)_o, 0 <= R^+ M_oo^-1 R <= R^+R / mu <= B on the coarse cube. W^+ M W is a polynomial of degree 4 in q, exact.
Fine cube, centre c: S(c+d) = Z diag(l) Z^+ + E(d); P = smallest |l|, Q = rest, G = |l_Q|^-1/2 E_QP, F = |l_Q|^-1/2 E_QQ |l_Q|^-1/2, |F| <= phi < 1:
  0 not in the spectrum if  l_P + E_PP - G^+ sg G + rest  is regular,  |rest| <= phi/(1-phi) G^+G;  first and second order in d are kept, all others are bounded by norms. The test in the cube is boxes() of cover2.py.
python cover3.py FILE LINE CUT E0 OUT      env: MC coarse cubes per axis, MF first fine cubes per axis, ML finest, KP kept radius, PART=i/m (coarse cubes), MW window levels"""
import itertools,hashlib
from pwfree import *
def mono(d):return [tuple(sum(1 for x in c if x==i) for i in range(3)) for c in itertools.combinations_with_replacement(range(3),d)]
MON=[e for d in range(5) for e in mono(d)];add=lambda a,b:tuple(x+y for x,y in zip(a,b));E1=mono(1);O=(0,0,0)
def crs(a,v):return torch.stack([a[1]*v[:,2]-a[2]*v[:,1],a[2]*v[:,0]-a[0]*v[:,2],a[0]*v[:,1]-a[1]*v[:,0]],1)
def lanczos(f,it=60):
    """extreme eigenvalues of eta"""
    g=torch.Generator(device=f.dev).manual_seed(1);v=torch.randn(1,3,f.N,dtype=C128,device=f.dev,generator=g);v/=v.norm();V=[v];T=np.zeros((it,it))
    for i in range(it):
        w=f.eta(V[i]);T[i,i]=float((V[i].conj()*w).sum().real)
        for _ in range(2):
            for u in V:w=w-(u.conj()*w).sum()*u
        b=float(w.norm())
        if i+1<it:T[i,i+1]=T[i+1,i]=b;V.append(w/b)
    x,z=np.linalg.eigh(T);return x[0]-b*abs(z[-1,0]),x[-1]+b*abs(z[-1,-1])
class Coarse:
    """reduction at the centre k0 (primitive coordinates) of a cube with half side h (cartesian)"""
    def __init__(s,f,k0,h,E0,kp,rng,tol0=3e-5,tol1=3e-3,bs=None,say=None):
        dv=f.dev;t0=time.time();q=(k0+f.c.gfix)@f.c.B;K=q.T.contiguous();r=q.norm(dim=1);ke=(r<kp).nonzero()[:,0];n=len(ke);p=3*n;out=torch.ones(f.N,dtype=torch.bool,device=dv);out[ke]=False;om=out.to(torch.float64);kap=float(r[out].min())-3**.5*h
        be=1/(1+(f.R-1)*f.fill);s.mu=min(rng[0]-.03*(rng[1]-rng[0]),be)*kap**2-E0;assert s.mu>0,'kept radius too small';bs=bs or max(1,min(64,int(4e8/f.m**3)));s.p=p;pc=(om/(be*(r**2)-E0).clamp_min(.05));Kd=lambda v:(K*v).sum(1);ax=torch.eye(3,dtype=torch.float64,device=dv)[:,:,None]
        eta=lambda Z:put(torch.cat([f.eta(z.to(dv)) for z in Z.split(bs)]));off=ev('OFF')=='1';put=(lambda x:x.cpu()) if off else (lambda x:x);M0=lambda v:om*(-crs(K,f.eta(crs(K,v)))+be*K*Kd(v)[:,None]-E0*v)            # outer part
        def cg(b,tol):
            x=pc*b;z=b-M0(x);y=pc*z;d=y.clone();rz=(z.conj()*y).sum((1,2)).real;nb=b.flatten(1).norm(dim=1).clamp_min(1e-12);i=0
            while float((z.flatten(1).norm(dim=1)).max())>tol and i<40:
                w=M0(d);a=(rz/(d.conj()*w).sum((1,2)).real.clamp_min(1e-300))[:,None,None];x=x+a*d;z=z-a*w;y=pc*z;o=rz;rz=(z.conj()*y).sum((1,2)).real;d=y+(rz/o.clamp_min(1e-300))[:,None,None]*d;i+=1
            s.it=i;return x
        I=torch.zeros(p,3,f.N,dtype=C128,device=dv)
        for a in range(3):I[torch.arange(n,device=dv)+a*n,a,ke]=1.
        W={O:torch.cat([v-cg(om*(-crs(K,f.eta(crs(K,v)))),tol0) for v in I.split(bs)])};del I;i0=s.it;hK=[]
        for i,e in enumerate(E1):
            o=[]
            for v in W[O].split(bs):o.append(cg(-om*(-crs(ax[i],f.eta(crs(K,v)))-crs(K,f.eta(crs(ax[i],v)))+be*(ax[i]*Kd(v)[:,None]+K*v[:,i:i+1])),tol1))
            W[e]=torch.cat(o)
        t1=time.time();D2=mono(2);Z={O:put(crs(K,W[O]))};L={O:om*Kd(W[O])}
        for i,e in enumerate(E1):Z[e]=put(crs(ax[i],W[O])+crs(K,W[e]));L[e]=om*(W[O][:,i]+Kd(W[e]))
        for e in D2:
            z=l=0
            for i in range(3):
                for j in range(3):
                    if add(E1[i],E1[j])==e:z=z+crs(ax[i],W[E1[j]]);l=l+om*W[E1[j]][:,i]
            Z[e],L[e]=put(z),l
        N_={e:eta(z) for e,z in Z.items()};gr=lambda a,b:a.reshape(p,-1).conj()@b.reshape(p,-1).T;S={e:torch.zeros(p,p,dtype=C128,device=dv) for e in MON}
        for a in Z:
            za=Z[a].to(dv)
            for b in Z:S[add(a,b)]+=gr(za,N_[b].to(dv))+be*gr(L[a],L[b])
        za=None
        for a in W:
            for b in W:S[add(a,b)]-=E0*gr(W[a],W[b])
        s.S=torch.stack([her(S[e]) for e in MON]);del S,Z;Ga=[]
        for e in [x for d in range(4) for x in mono(d)]:                                       # residual of the outer waves, order by order
            R=torch.zeros(p,3,f.N,dtype=C128,device=dv)
            if e in N_:R+=-crs(K,N_[e].to(dv))+be*K*L[e][:,None]
            for i in range(3):
                g=tuple(x-y for x,y in zip(e,E1[i]))
                if g in N_:R+=-crs(ax[i],N_[g].to(dv))+be*ax[i]*L[g][:,None]
            if e in W:R-=E0*W[e]
            R=R*om;Ga.append(her(gr(R,R))*h**(2*sum(e)));del R
        s.Ga=torch.stack(Ga)                                                                     # kept for repeated tests
        ta=[float(torch.linalg.matrix_norm(x,2))**.5+1e-10 for x in Ga];s.B=sum(x/t for x,t in zip(Ga,ta))*sum(ta)/s.mu+1e-7*torch.eye(p,dtype=C128,device=dv)        # rounding; |sum v_a|^2 <= (sum t_a) sum |v_a|^2 / t_a
        s.h=h;s.info=f'kept {n} mu {s.mu:.3f} iterations {i0} {s.it} |B| {float(torch.linalg.matrix_norm(s.B,2)):.1e} {t1-t0:.0f}+{time.time()-t1:.0f}s'
    @classmethod
    def load(C,f,F,x,mc,E0,h,kp,k0,rng):
        """the same object from a saved polynomial (SAVE), with the present bounds"""
        d=torch.load(F,map_location=f.dev,weights_only=False);assert d['key']==f.key,'saved reduction of another crystal, cut-off or kept radius';assert list(d['x'])==list(x) and d['mc']==mc and d['E0']==E0 and abs(d['h']-h)<1e-12;s=object.__new__(C);r=((k0+f.c.gfix)@f.c.B).norm(dim=1);kap=float(r[r>=kp].min())-3**.5*h;be=1/(1+(f.R-1)*f.fill)
        s.mu=min(rng[0]-.03*(rng[1]-rng[0]),be)*kap**2-E0;assert s.mu>0;s.S=d['S'];s.p=s.S.shape[-1];assert s.p==3*int((r<kp).sum());Ga=d['Ga'];ta=[float(torch.linalg.matrix_norm(v,2))**.5+1e-10 for v in Ga];s.B=sum(v/t for v,t in zip(Ga,ta))*sum(ta)/s.mu+1e-7*torch.eye(s.p,dtype=C128,device=f.dev);s.h=h;s.Ga=Ga
        s.info=f'kept {s.p//3} mu {s.mu:.3f} from file |B| {float(torch.linalg.matrix_norm(s.B,2)):.1e}';return s
    def at(s,c):
        """Taylor coefficients of the polynomial at c"""
        from math import comb
        A=torch.zeros(len(MON),len(MON),dtype=torch.float64)
        for j,e in enumerate(MON):
            for i,g in enumerate(MON):
                if all(x<=y for x,y in zip(g,e)):A[i,j]=np.prod([comb(e[a],g[a])*c[a]**(e[a]-g[a]) for a in range(3)])
        return torch.einsum('ij,jab->iab',A.to(s.S.device).to(C128),s.S)
    def test(s,c,h,mw=200):
        T=s.at(c);l,Z=torch.linalg.eigh(her(T[0]));j=l.abs().sort()[1];mw=min(mw,s.p//2);a=l.abs()[j];i=mw-20+int((a[mw-19:mw+1]-a[mw-20:mw]).argmax())+1 if mw>40 else mw;P,Q=j[:i],j[i:];lq=l[Q];iq=lq.abs()**-.5;ZP,ZQ=Z[:,P],Z[:,Q]*iq;sg=torch.sign(lq);n2=lambda X:float(torch.linalg.matrix_norm(her(X),2))*(1+1e-9);n2r=lambda X:n2(X.mH@X)**.5
        TP=T@ZP;PP=ZP.mH@TP;QP=ZQ.mH@TP;id1=[MON.index(e) for e in E1];F=[her(ZQ.mH@(T[k]@ZQ)) for k in id1];ph1=n2(sum(x@x for x in F))**.5;d1=3**.5*h
        fx=gx=ex=0.;g2=1/float(lq.abs().min())
        for k,e in enumerate(MON):
            o=sum(e)
            if o>=2:fx+=h**o*float(torch.linalg.matrix_norm(T[k]))*g2 if o>2 else h**o*n2(ZQ.mH@(T[k]@ZQ));gx+=h**o*n2r(QP[k])
            if o>=3:ex+=h**o*n2(PP[k])
        bP=n2(ZP.mH@s.B@ZP);bQ=n2(ZQ.mH@s.B@ZQ);fx+=bQ;gx+=(bP*bQ)**.5;ex+=bP;G=QP[id1];g1=d1*n2(sum(x.mH@x for x in G))**.5;ph=ph1*d1+fx
        if ph>=.7:return False,0,0,dict(ph=ph)
        x=(2*g1*gx+gx**2)/(1-ph)+ex+fx/(1-ph)**2*g1**2
        W=torch.stack([torch.stack([G[a].mH@(sg[:,None]*G[b]) for b in range(3)]) for a in range(3)]);B=torch.stack([torch.stack([G[a].mH@G[b] for b in range(3)]) for a in range(3)])
        PB=torch.cat([torch.cat([PP[MON.index(add(E1[a],E1[b]))]*(1 if a==b else .5) for b in range(3)],1) for a in range(3)]);cP=n2(PB)      # |sum da db PP_ab| <= cP |d|^2
        for a in range(3):B[a,a]+=cP*torch.eye(len(P),dtype=C128,device=B.device)
        for a in range(3):
            for b in range(3):W[a,b]-=PP[MON.index(add(E1[a],E1[b]))]*(1 if a==b else .5)
        D=dict(w=l[P],V=torch.stack([her(PP[k]) for k in id1]),W=W,B=B,Dl=1.,L=ph1,r=x/11,w0=0.,m=len(P));ok,n,fi=boxes(D,h);return ok,n,fi,dict(ph=ph,x=x,near=float(l.abs().min()),win=g2**-1,neg=int((l<0).sum()))
def main():
    F,L,cut,E0,OUT=sys.argv[1:6];E0=float(E0);dv=ev('DEV','cuda');t0=time.time();l=load(F,int(L));l['R']=float(ev('RR',str(l['R'])));y=np.array(l['y']);sc=l['lat']=='sc';fcc=l['lat']=='fcc';assert not CHAN;ib=cub(l['lat']);c=crystal(l,float(cut),dv,int(ev('MG','0')));three=l.get('sg','')=='R'
    if three:v=y[1:];assert abs(Sym(c,'R').proj(v)-v).max()<1e-6*abs(v).max(),'no threefold axis'
    Q=np.rint(2*(c.gfix.cpu().numpy()@np.linalg.inv(ib)+(0 if fcc else .5))).astype(int) if three else None
    if three:
        T={tuple(v) for v in Q};nc=sum(tuple(np.roll(v,1)) not in T for v in Q);print('waves without a partner under the threefold axis',nc,flush=True)
    f=Free(c,y,l['R']);rng=lanczos(f);f.key=hashlib.sha256(repr((l['y'],l['R'],l['lat'],l['n'],l['mode'],l.get('gm'),float(cut),c.M,ev('KP'),ev('FFD'),c.gfix.tolist())).encode()).hexdigest();u=float(np.linalg.norm(c.b[0])/(1 if sc else 3**.5 if fcc else 2**.5));mc=int(ev('MC','4'));mf=int(ev('MF','32'));ml=int(ev('ML','256'));kp=float(ev('KP','1.6'));assert mf>=mc and mf%mc==0;print(l.get('tag'),'index %.4f'%l['R']**.5,'waves',c.Nw,'box',f.m,'eta %.5f %.5f'%rng,'2pi/a %.4f'%u,'E0',E0,f'{time.time()-t0:.0f}s',flush=True)
    dom=(lambda g:g[(g[:,0]+1>g[:,1])&(g[:,0]+1>g[:,2])]) if three else (lambda g:g);cube=lambda m:np.stack(np.meshgrid(*[np.arange(m)]*3,indexing='ij'),-1).reshape(-1,3);g=dom(cube(mc))
    if sc:                                                                                     # cell [0,1]^3 of the reciprocal lattice; k -> 1-k (time reversal) and the threefold axis map cubes to cubes: one per orbit, all its fine cubes are tested
        orb=lambda v:[tuple(np.roll(w,i)) for w in (v,mc-1-v) for i in range(3 if three else 1)];g=np.array([v for v in cube(mc) if tuple(v)==min(orb(v))]);assert {w for v in g for w in orb(v)}=={tuple(v) for v in cube(mc)};dom=lambda g:g
        S={tuple(v) for v in Q} if three else {tuple(v) for v in np.rint(2*(c.gfix.cpu().numpy()+.5)).astype(int)};assert all(tuple(-x for x in v) in S for v in S) and (not three or nc==0),'wave set not symmetric'
    if fcc:                                                                                    # reciprocal lattice (-1,1,1)u ...: all cubes modulo translations, threefold axis and k -> -k, of every class the one nearest to Gamma; the wave set is centred at Gamma
        assert abs(c.b/u@ib-np.eye(3)).max()<1e-9;im=lambda v:[np.roll(w,i) for w in (v,-1-v) for i in range(3 if three else 1)];tr=lambda w:min(tuple((w+s)%(2*mc)) for s in (0,mc));key=lambda v:min(tr(w) for w in im(v));D={}
        for v in sorted((cube(4*mc)-2*mc).tolist(),key=lambda v:(sum((2*x+1)**2 for x in v),v)):D.setdefault(key(np.array(v)),v)
        assert set(D)=={key(v) for v in cube(2*mc)} and len({tr(w) for v in D.values() for w in im(np.array(v))})==4*mc**3;g=np.array(list(D.values()));dom=lambda g:g
        S={tuple(v) for v in np.rint(2*(c.gfix.cpu().numpy()@np.linalg.inv(ib))).astype(int)};assert all(tuple(-x for x in v) in S for v in S) and (not three or nc==0),'wave set not symmetric'
    tot=len(g);a,b=(int(v) for v in ev('PART','0/1').split('/'));assert 0<=a<b;g=g[a::b];rec=[]
    if ev('CUBE'):g=np.array([[int(v) for v in q.split(',')] for q in ev('CUBE').split(';')]);b=-1       # chosen coarse cubes only: never 'COVERED'
    for x in g:
        ce=(x+.5)/mc;k0=torch.as_tensor(ce@ib,device=c.dev);sf_=f"{ev('SAVE')}/c_{x[0]}_{x[1]}_{x[2]}.pt";old=bool(ev('SAVE')) and os.path.exists(sf_);C=Coarse.load(f,sf_,x,mc,E0,u/2/mc,kp,k0,rng) if old else Coarse(f,k0,u/2/mc,E0,kp,rng);print('coarse',x,C.info,flush=True)
        if ev('SAVE') and not old:torch.save(dict(key=f.key,x=x,mc=mc,E0=E0,h=C.h,mu=C.mu,S=C.S.cpu(),Ga=C.Ga.cpu(),rng=rng),sf_+'.t');os.replace(sf_+'.t',sf_)
        del C.Ga
        m=mf;z=dom(x*(mf//mc)+cube(mf//mc));n=nb=0;t=time.time();nr=9.;xm=pm=0.;left=0
        while len(z):
            op=[]
            for v in z:
                ok,k,fi,i=C.test(((v+.5)/m-ce)*u,u/2/m,int(ev('MW','200')));n+=1;nb+=k;nr=min(nr,i.get('near',9.));xm=max(xm,i.get('x',0.) if ok else 0);pm=max(pm,i['ph'])
                if ev('VERB'):print('  ',v,m,ok,k,fi,i,flush=True)
                if not ok:op.append(v)
            if op and (m>=ml or nr<1e-9):left=len(op);break
            z=dom((2*np.array(op)[:,None]+cube(2)[None]).reshape(-1,3)) if op else [];m*=2
        print(f'  fine cubes {n}, boxes {nb}, finest 1/{m if left else m//2}, smallest |level| {nr:.2e}, bound {xm:.1e}, phi {pm:.2f}, open {left}, {time.time()-t:.0f}s',flush=True);rec.append(dict(x=x.tolist(),fine=n,boxes=nb,finest=m if left else m//2,near=nr,bound=xm,open=left));json.dump(dict(E0=E0,cut=float(cut),waves=c.Nw,R=l['R'],part=f'{a}/{b}',coarse=mc,total=tot,rec=rec,y=l['y'],eta=rng,seconds=time.time()-t0),open(OUT,'w'));del C
    bad=sum(r['open'] for r in rec);print(('CHOSEN CUBES DONE' if b<0 else 'COVERED' if b==1 else f'PART {a}/{b} COVERED') if not bad else f'OPEN {bad}',len(rec),'of',tot,'coarse cubes',f'{time.time()-t0:.0f}s',flush=True)
if __name__=='__main__':main()
