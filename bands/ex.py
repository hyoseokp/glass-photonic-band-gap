"""Largest gap by exchange. At one crystal the edge bands of MANY k-points (all within reach of the step) and all their derivatives are kept; the best step of length D is tried, the whole zone is searched there, and points that
spoil the step are added at the same crystal until the zone keeps more than half of the promised gain. The ratio R falls along gap = AIM.
python ex.py OUT.jsonl MINUTES LAT N P1 SEED file:PATTERN[,PATTERN..][:gap] R0      (EX=1 python spmd.py NGPU same arguments); environment as in seq.py, and ADD, SEP2, DMIN, DMAX, UP, MR, STEP (first change of R in %)"""
import seq
from seq import *
env=os.environ.get
def join(A,B):
    A.B=torch.cat([A.B,B.B]);A.w=torch.cat([A.w,B.w]);A.Kr=np.vstack([A.Kr,B.Kr])
    if hasattr(A,'w_'):A.w_=torch.cat([A.w_,B.w_])
    return A
def far(P,K,sep,m):
    """the first m points of P farther than sep from all of K and from each other"""
    o=[]
    for p in P:
        if near(p,K).min()>sep and (not o or near(p,np.array(o)).min()>sep):o.append(p)
        if len(o)==m:break
    return np.array(o).reshape(-1,3)
def whole(C,y,R,nk,E0,old,seed,keep,m=200,rnd=300,it=7):
    """seq.zone, but the local extrema found by the ascents come back too (points, two edge bands), and near the edges the kept points may lie four times closer: a narrow extremum is known only by a point at its top"""
    eh=C.eh(y,R);h0=1/max(nk);K=C.mesh(nk,rnd,seed)+(np.random.default_rng(seed).random(3)-.5)*h0
    if C.sym:K=C.sym.irr(K)
    K=np.vstack([old,K])
    for _ in range(3):
        w=C.bands(eh,K,E0);e=(w[:,0].max()+w[:,1].min())/2;ok=abs(e-E0)<.006*E0;E0=e
        if ok:break
    P=[];sd=[]
    for b,sg in ((0,1),(1,-1)):
        p=[]
        for i in np.argsort(-sg*w[:,b])[:60*m]:
            if not p or near(K[i],np.array(p)).min()>APX*h0:p.append(K[i])
            if len(p)==m:break
        P+=p;sd+=[b]*len(p)
    P,sd=np.array(P),np.array(sd);sg=1-2*sd;r=np.arange(len(P));wP,g=C.bands(eh,P,E0,1,True);v=sg*wP[r,sd];g=sg[:,None]*g[r,sd];h=np.full(len(P),.12*h0)*np.linalg.norm(C.b,axis=1).mean();ib=np.linalg.inv(C.b)
    for _ in range(it):
        Q=P+(h/np.linalg.norm(g,axis=1).clip(1e-12))[:,None]*g@ib;w2,g2=C.bands(eh,Q,E0,1,True);v2=sg*w2[r,sd];up=v2>v;P[up],v[up],g[up],wP[up]=Q[up],v2[up],(sg[:,None]*g2[r,sd])[up],w2[up];h=np.where(up,1.5*h,.35*h)
    if C.sym:P=C.sym.irr(P)
    K=np.vstack([P,K]);w=np.vstack([wP,w]);l,u=w[:,0].max(),w[:,1].min();E=(l+u)/2;d=np.minimum(l-w[:,0],w[:,1]-u);o=np.argsort(d,kind='stable');K,d=K[o],d[o];s0=float(env('SEP','.012'))*(C.n/136)**(1/3);q=[0]
    for i in range(1,min(len(K),4*keep)):
        if near(K[i],K[q]).min()>s0*min(1.,.25+d[i]/E/.002):
            q.append(i)
            if len(q)==keep:break
    return 2*(u-l)/(u+l),E,K[q],d[q],(P,wP)
APX=float(env('APX','.35'));GO=float(env('GOUT','-.002'))
def run(C,y,R,K,OUT,END,tag,NK,nb,na,D,aim,fix,maxit=10**6,q0=None):
    T=seq.time;t0=T.time();y=y.copy();y[1:]=C.sym.proj(y[1:]) if C.sym else y[1:];y[1:]/=np.linalg.norm(y[1:]);kw=dict(m=int(env('ME','200')),rnd=300);se=float(env('SEP3','.0015'))*(C.n/136)**(1/3);add=int(env('ADD','400'));sep=float(env('SEP2','.008'))*(C.n/136)**(1/3);lo,hi=float(env('DMIN','.01')),float(env('DMAX','.06'));up=int(env('UP','25'));MR=int(env('MR','3'))
    K=C.mesh(4) if K is None else np.vstack([C.mesh(4),K]);E=float(C.bands(C.eh(y,R),K[:6],.5,1,full=True).mean());keep=int(1.3*na)
    for i in range(2):g,E,K,d,_=whole(C,y,R,NK,E,K,i,keep,**kw)                             # twice: the second search starts from the points of the first
    best=None;low=0
    for it in range(maxit):
        t1=T.time()
        if g>.3*aim and (best is None or (g>best[2] if fix else R-g/.06<best[0]-best[2]/.06)):best=(R,y.copy(),g,E,K)
        if g>GO or t1>END or low>=3:open(OUT,'a').write(json.dumps(dict(tag=tag,sh=env('SHEAR',''),gm=float(env('GM','1.06')),lat=C.lat,n=C.n,mode=C.mode,sg=env('SG',''),R=R,index=R**.5,g=g,E=E,fill=C.fill(y),nk=len(K),t=t1-t0,pw=env('PW',''),y=[round(float(v),6) for v in y],k=K[:80].round(5).tolist()))+'\n')
        if t1>END or low>=3:break                                                            # low: nothing left to gain here
        Mo=seq.Model(C,y,R,K[:na],E,nb);got=None;q=None;Ka=K[:na];txt='';t2=T.time()
        for r in range(MR):
            z,gm,sl,q=Mo.best(D,0.,q);dR=0.
            if sl>0 and not fix:
                if gm>aim:dR=-min(.06*(R-1),.9*(gm-aim)/sl)
                elif it>=up and gm<.7*aim:dR=min(.01*(R-1),(aim-gm)/sl)
                if dR:z,gm,sl,q=Mo.best(D,dR,q)
            R2=max(1.05,R+dR);zz=Mo.wide(z);y2=y+zz[:-1];y2[1:]/=np.linalg.norm(y2[1:]);pr=gm-g-sl*dR
            w=Mo.al(torch.linalg.eigvalsh(Mo.ham(z))[:,Mo.nb-1:Mo.nb+1].cpu().numpy());Kl=Mo.al(Mo.Kr);o=np.argsort(np.minimum(w[:,0].max()-w[:,0],w[:,1]-w[:,1].min()))[:keep]
            g2,E2,K2,d2,X=whole(C,y2,R2,NK,E,Kl[o[:2*na//3]],10*it+r+2,keep,**kw);ga=g2-g-sl*dR;txt+=f' | {len(Kl)} points, D {D:.3f}, promised {100*pr:+.3f} kept {100*ga:+.3f}'
            if got is None or ga>got[0]:got=(ga,y2,R2,g2,E2,K2,d2,pr)
            if ga>.5*pr or pr<2e-5 or T.time()>END:break
            ed=(w[:,0].max(),w[:,1].min());vi=np.maximum(X[1][:,0]-ed[0],ed[1]-X[1][:,1]);j=np.argsort(-vi);j=j[vi[j]>3e-5*E];P=far(X[0][j],Kl,se,add);txt+=f' ({len(j)} violate, {len(P)} new)'
            if r==MR-1 or not len(P):break
            Mo=join(Mo,seq.Model(C,y,R,P,E,nb));Ka=np.vstack([P,Ka])
            if ga<0 and r:D=max(lo,.6*D)
        ga,y2,R2,g2,E2,K2,d2,pr=got;del Mo;ex_=(R-(g-aim)/sl) if sl>0 else R
        print(f'{tag} it {it} R {R:.4f} index {R**.5:.4f} gap {100*g:+.3f} expected index {max(ex_,1)**.5:.4f} range {100*d[-1]/E:.2f} %{txt} times {T.time()-t0:.0f}: {t2-t1:.0f}, {T.time()-t2:.0f}s',flush=True)
        if ga>0:y,R,g,E,K,d=y2,R2,g2,E2,K2,d2
        else:K=np.vstack([Ka,K])
        D=min(hi,1.3*D) if ga>.75*pr else max(lo,.7*D) if ga<.5*pr else D
        low=low+1 if ga<4e-5 or pr<4e-5 else 0
    print(f'RESULT {tag} n {C.n} index {best[0]**.5 if best else None} gap {100*best[2] if best else None} % fill {C.fill(best[1]) if best else None}',flush=True);return best,(y,R,g,E,K)
def main():
    if '_best' in sys.argv[1] and not env('FINE','') and not env('CQ',''):                     # last stage of a search: half of the time at the cut-off of the search, then at a finer one, because a gap tuned at cut-off 2 is .1 to .2 % too large
        import subprocess;a=sys.argv;m=float(a[2]);f=a[1].replace('_best','_fine');t=time.time()
        subprocess.run([sys.executable,'ex.py',a[1],str(.45*m),*a[3:]],env={**os.environ,'FINE':'1'});left=m-(time.time()-t)/60
        subprocess.run([sys.executable,'ex.py',f,str(left-(4 if left>20 else 0)),*a[3:7],f'file:{a[1]}:-1',a[8]],env={**os.environ,'FINE':'1','CQ':'2.6' if int(a[4])<250 else '2.3','NA':'1500','D0':'.02'});return
    a=sys.argv;OUT,MIN,lat,n,mode,seed,start,R0=a[1],float(a[2]),a[3],int(a[4]),a[5],int(a[6]),a[7],float(a[8]);END=seq.time.time()+60*MIN;FX=env('FIX','')=='1';torch.set_num_threads(int(env('NT','8')));torch.backends.cuda.matmul.allow_tf32=False;torch.set_grad_enabled(False)
    pw=tuple(float(v) for v in env('PW','.62,1.42').split(','));C=seq.FF(lat,n,mode,pw=pw,cq=float(env('CQ','2')),gm=float(env('GM','1.06')),dev=env('DEV','cuda'));SG=env('SG','');C.sym=Sym(C,SG) if SG else None;C.pw_=pw;NK=[int(v) for v in env('NK','12,16').split(',')];nb=int(env('NB','5'));na=int(env('NA','2400'));aim=float(env('AIM','.003'));rng=np.random.default_rng(seed)
    import glob;q=start.split(':');gm=float(q[2]) if len(q)>2 else -.01;Y=[];key=(lambda l:-l['g']-.06*(R0-l['R'])) if FX else (lambda l:l['R']-l['g']/.06);tag=f'{lat}{n}_{SG or mode}_ex_s{seed}'
    for f in sorted(f for p in q[1].split(',') for f in glob.glob(p)):
        L=[l for l in rd(f) if l.get('n')==n and l.get('lat')==lat and l.get('mode')==mode and l['g']>gm and 'y' in l and (not SG or l.get('sg')==SG) and (not FX or abs(l['R']-R0)<float(env('RTOL','.08'))*(R0-1))]
        if L:Y.append(min(L,key=key))
    Y.sort(key=key);l=Y[min(seed,len(Y)-1)];y,R,K=np.array(l['y']),R0 if FX else l['R'],np.array(l['k']) if 'k' in l else None;print(f'{tag}: start {l["tag"]} index {R**.5:.4f} stored gap {100*l["g"]:+.3f} %, {len(Y)} files; waves {C.Nw} kept {C.pb-C.pa} parameters {C.np} grid {C.M} k grids {NK} batch {C.chunk()} k in model {na}',flush=True);i=0;top=None;D=float(env('D0','.03'))
    while seq.time.time()<END:
        b,s=run(C,y,R,K,OUT,END,f'{tag}{"abcdefghijklmnopqrstuvwxyz"[i%26]}',NK,nb,na,D,aim,FX);i+=1
        if b and (top is None or (b[2]>top[2] if FX else b[0]-b[2]/.06<top[0]-top[2]/.06)):top=b
        o=top if top else (s[1],s[0],s[2],s[3],s[4]);z=rng.standard_normal(C.np-1)*(np.abs(o[1][1:])+.5/C.np**.5);z=C.sym.proj(z) if C.sym else z;y=o[1].copy();y[1:]+=float(env('KICK','.15'))*(.4+rng.random())*z/np.linalg.norm(z);R,K=o[0],o[4]
    print(f'RESULT {tag} lowest index {top[0]**.5 if top else None} gap {100*top[2] if top else None} %',flush=True)
if __name__=='__main__':main()
