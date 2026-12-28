# python fc_refine.py tag scanfile N method ncand out.json : refine the best distinct candidates of both band edges with iterated effective Hamiltonians
import fc_kp as K, fc_scan as S, numpy as np, time, sys, json, multiprocessing as mp
from scipy.optimize import minimize
P=S.P
def dist(a,b):
    """Distance of two k-points modulo reciprocal lattice, threefold axis and time reversal."""
    x=np.stack(np.meshgrid(*[np.arange(-2,3)]*3,indexing='ij'),-1).reshape(-1,3); x=x[x.sum(1)%2==0]
    return min(np.sqrt(((np.roll(s*np.asarray(b),r)-a+x)**2).sum(1)).min() for s in (1,-1) for r in range(3))
def distinct(k,val,num,dmin):
    out=[]
    for i in np.argsort(val):
        if all(dist(k[i],k[j])>dmin for j in out): out.append(i)
        if len(out)==num: break
    return out
def refine(a):
    tag,edge,k,N,method,hb,steps=a
    if tag not in S.C: S.C[tag]=S.Saved('coef_%s.npz'%tag)
    c=S.C[tag]; k=np.array(k,float); tr=[]; sg=-1 if edge=='lower' else 1; idx=hb-1 if edge=='lower' else hb
    for it in range(steps+1):
        md=K.model(c,P*k,N,method,hb); tr.append((k.tolist(),md[0][hb-2:hb+2].tolist()))
        if it==steps: break
        r=.04 if it==0 else .02; f=lambda x: sg*K.evaluate(md,x[None])[0][idx]+10*max(0,np.linalg.norm(x)-r)
        g=np.random.default_rng(it).normal(size=(400,3)); g*=(r*np.random.default_rng(9).random(400)**(1/3)/np.linalg.norm(g,axis=1))[:,None]; g=np.vstack([np.zeros(3),g]); v=sg*K.evaluate(md,g)[:,idx]
        x=minimize(f,g[v.argmin()],method='Nelder-Mead',options=dict(xatol=2e-5,fatol=1e-8,maxiter=400,initial_simplex=g[v.argmin()]+.004*np.vstack([np.zeros(3),np.eye(3)]))).x; k=k+x
    best=min(tr,key=lambda t:sg*t[1][1 if edge=='lower' else 2]); return edge,best[0],best[1],tr[0],[t[1][1 if edge=='lower' else 2] for t in tr]
def main():
    tag,sf,N,me,nc,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),sys.argv[6]; z=np.load(S.fl.D+sf)
    if 'klo' in z: kl,vl,kh,vh=z['klo'],-z['lo'],z['khi'],z['hi']
    else:
        g=np.linalg.norm(z['G'],axis=2); kl=kh=z['k']; vl=-(z['W'][:,1]+.03*g[:,1]); vh=z['W'][:,2]-.03*g[:,2]
    jobs=[(tag,'lower',kl[i],N,me,16,2) for i in distinct(kl,vl,nc,.05)]+[(tag,'upper',kh[i],N,me,16,2) for i in distinct(kh,vh,nc,.05)]
    t=time.time(); print(tag,'N',N,me,len(jobs),'candidates',flush=True)
    with mp.Pool(S.fl.NPROC) as p: r=p.map(refine,jobs,chunksize=1)
    for e in ('lower','upper'):
        q=sorted([x for x in r if x[0]==e],key=lambda x:-x[2][1] if e=='lower' else x[2][2])
        for x in q: print(e,np.round(x[1],4).tolist(),'E',np.round(x[2],6).tolist(),'start',np.round(x[3][0],3).tolist(),'path',np.round(x[4],6).tolist())
    lo=max(x[2][1] for x in r if x[0]=='lower'); hi=min(x[2][2] for x in r if x[0]=='upper'); print('==> %s N=%d %s refined lower %.6f upper %.6f gap %.4f %%  (%.0f s)'%(tag,N,me,lo,hi,200*(hi-lo)/(hi+lo),time.time()-t))
    json.dump([dict(edge=x[0],k=list(x[1]),E=list(x[2])) for x in r],open(S.fl.D+out,'w'))
if __name__=='__main__': main()
