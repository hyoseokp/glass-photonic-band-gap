# python fc_big.py tag cand.json out.json method N1,N2,.. nlow nup : band edges at many k-points and large cut-off.
# Shift-invert Lanczos on the dense matrix (one LU factorisation, single precision); shift in the middle of the local gap, followed from N to N.
import os
for _v in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ.setdefault(_v,"8")
import sys, json, time, numpy as np
import fc_lib as fl
from fc_lib import Saved
P=2*np.pi
def edge(c,k,N,me,sig,dtype=np.complex64,steps=44):
    """E_n, E_n+1 (units k_n^2): eigenvalues next to sig (which must lie in the local gap)."""
    k=P*np.asarray(k,float); m=c.waves(k,N); H=c.ham(k,m,me,dtype); n=H.shape[0]; H[np.diag_indices(n)]-=dtype(sig*c.kn2)
    lu=fl.sla.lu_factor(H,overwrite_a=True,check_finite=False); r=np.random.default_rng(0); q=r.normal(size=n)+1j*r.normal(size=n); q/=np.linalg.norm(q)
    Q=np.zeros((n,steps+1),complex,order='F'); Q[:,0]=q; T=np.zeros((steps,steps))
    for j in range(steps):
        z=fl.sla.lu_solve(lu,Q[:,j].astype(dtype),check_finite=False).astype(complex); T[j,j]=np.vdot(Q[:,j],z).real
        for _ in (0,1): z-=Q[:,:j+1]@(Q[:,:j+1].conj().T@z)
        b=np.linalg.norm(z); Q[:,j+1]=z/b
        if j+1<steps: T[j,j+1]=T[j+1,j]=b
    def pick(s): th=np.linalg.eigvalsh(T[:s,:s]); return sig+1/th[0]/c.kn2, sig+1/th[-1]/c.kn2      # most negative / most positive theta
    a,b2=pick(steps),pick(steps-6); return a[0],a[1],max(abs(a[0]-b2[0]),abs(a[1]-b2[1]))
if __name__=='__main__':
    tag,cf,out,me,Ns,nl,nu=sys.argv[1:8]; c=Saved('coef_%s.npz'%tag); r=json.load(open(fl.D+cf)); sel=[]
    for e,key,m in (('lower',lambda x:-x['E'][1],int(nl)),('upper',lambda x:x['E'][2],int(nu))):
        q=[]
        for x in sorted([x for x in r if x['edge']==e],key=key):
            if all(abs(x['E'][1]-y['E'][1])+abs(x['E'][2]-y['E'][2])>1e-5 for y in q): q.append(x)
        sel+=q[:m]
    res=json.load(open(fl.D+out)) if os.path.exists(fl.D+out) else []; mid={}
    for i,x in enumerate(sel):
        old=[z for z in res if z['method']==me and z['k']==x['k'] and z['tag']==tag]
        if old: z=max(old,key=lambda z:z['N']); mid[i]=(z['E'][0]+z['E'][1])/2
        elif me=='fff': mid[i]=(x['E'][1]+x['E'][2])/2
        else:
            k=P*np.array(x['k']); w=c.bands(k,700,me,c.n,c.n+1)/c.kn2; mid[i]=w.mean()
    for N in map(int,Ns.split(',')):
        t=time.time()
        for i,x in enumerate(sel):
            if any(z['N']==N and z['method']==me and z['k']==x['k'] and z['tag']==tag for z in res): continue
            a,b,err=edge(c,x['k'],N,me,mid[i]); mid[i]=(a+b)/2; res.append(dict(tag=tag,k=x['k'],edge=x['edge'],N=N,method=me,E=[a,b],lanczos=err))
            print('%-9s %-5s %-6s N=%5d k=%-26s E_n %.6f E_n+1 %.6f (Lanczos %.0e) %.0f s'%(tag,x['edge'],me,N,np.round(x['k'],4).tolist(),a,b,err,time.time()-t),flush=True)
        json.dump(res,open(fl.D+out,'w')); q=[z for z in res if z['N']==N and z['method']==me and z['tag']==tag]; lo=max(z['E'][0] for z in q); hi=min(z['E'][1] for z in q)
        print('   ==> %s %s N=%d (%d k-points): lower %.6f upper %.6f gap %.4f %%  [%.0f s]'%(tag,me,N,len(q),lo,hi,200*(hi-lo)/(hi+lo),time.time()-t),flush=True)
