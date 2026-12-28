# Dense whole-zone search: at every mesh point an effective Hamiltonian for the 2*hb bands around the gap,
#   H(dk) = E + dk_a A^a + dk_a dk_b M^ab ,
# where M contains ALL remote states (transverse ones through a linear solve, the longitudinal zero modes explicitly).
# It is evaluated on a sub-mesh filling the Wigner-Seitz cell of the mesh point.
import fc_scan as S, numpy as np, time, sys, multiprocessing as mp, scipy.linalg as sla
P=S.P; I3=np.eye(3)
def model(c,k,N,method,hb=12,dtype=np.complex64):
    k=np.asarray(k,float); m=c.waves(k,N); eta=c.eta(m,method,dtype); H=c.ham(k,m,method,dtype,eta); H0=H.copy()
    w,Z=sla.eigh(H,subset_by_index=[c.n-hb,c.n+hb-1],driver='evr',overwrite_a=True,check_finite=False); nb=2*hb; M=len(m)
    q=k+m@c.G; qn=np.linalg.norm(q,axis=1); qh=np.where(qn[:,None]>1e-9,q/np.maximum(qn,1e-9)[:,None],np.array([[0,0,1.]]))
    a=np.where(np.abs(qh[:,[2]])<0.9,np.array([[0,0,1.]]),np.array([[1.,0,0]])); u=np.cross(a,qh); u/=np.linalg.norm(u,axis=1)[:,None]; v=np.cross(qh,u)
    def ap(F):      # eta applied to F[G,xyz,p]
        if not isinstance(eta,dict): return np.einsum('gh,hap->gap',eta,F,optimize=True)
        F=[np.ascontiguousarray(F[:,j]) for j in range(3)]; return np.stack([sum(eta[min(i,j),max(i,j)]@F[j] for j in range(3)) for i in range(3)],1)
    Z=Z.astype(complex); d=u[:,:,None]*Z[:M,None]+v[:,:,None]*Z[M:,None]; Hf=np.cross(d,qh[:,:,None],axis=1); De=qn[:,None,None]*d
    e=ap(De.astype(dtype)).astype(complex); h1=np.cross(u,qh); h2=np.cross(v,qh); Eb=0.5*(w[hb-1]+w[hb])
    X=[np.cross(I3[i][None,:,None],Hf,axis=1) for i in range(3)]; Y=[ap(x.astype(dtype)).astype(complex) for x in X]; b=[]; l=[]
    for i in range(3):
        F=-np.cross(q[:,:,None],Y[i],axis=1)-np.cross(I3[i][None,:,None],e,axis=1)
        b.append(np.concatenate([np.einsum('ga,gap->gp',h1,F),np.einsum('ga,gap->gp',h2,F)])); l.append(np.einsum('ga,gap->gp',qh,F))
    A=np.array([Z.conj().T@x for x in b]); R=np.concatenate([x-Z@(Z.conj().T@x) for x in b],1)
    H0[np.diag_indices(2*M)]-=Eb; x=sla.solve(H0,R.astype(dtype),assume_a='gen',overwrite_a=True,check_finite=False).astype(complex); x-=Z@(Z.conj().T@x)
    Q=np.zeros((3,3,nb,nb),complex); dl=0.5*((w-Eb)[:,None]+(w-Eb)[None,:]); iE=0.5*(1/w[:,None]+1/w[None,:])   # energy denominators to first order around mid-gap
    for i in range(3):
        for j in range(3):
            Q[i,j]=np.einsum('gap,gar->pr',X[i].conj(),Y[j])-R[:,i*nb:(i+1)*nb].conj().T@x[:,j*nb:(j+1)*nb]-dl*(x[:,i*nb:(i+1)*nb].conj().T@x[:,j*nb:(j+1)*nb])+(l[i].conj().T@l[j])*iE
    A=0.5*(A+A.conj().transpose(0,2,1)); Q=0.5*(Q+Q.transpose(1,0,2,3)); Q=0.5*(Q+Q.conj().transpose(0,1,3,2))
    return w/c.kn2, A*P/c.kn2, Q*P**2/c.kn2
def evaluate(md,dk):
    w,A,Q=md; H=np.diag(w)[None]+np.einsum('ta,apr->tpr',dk,A)+np.einsum('ta,tb,abpr->tpr',dk,dk,Q,optimize=True); return np.linalg.eigvalsh(H)
def ws_cell(n,s,B):
    """Sub-points j/(n s), units 2pi/a, that are at least as close to 0 as to any other mesh point."""
    r=np.arange(-s,s+1); y=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)/(n*s)@B; g=np.stack(np.meshgrid(*[np.arange(-2,3)]*3,indexing='ij'),-1).reshape(-1,3)/n@B
    d2=((y[:,None]-g[None])**2).sum(2); return y[(y**2).sum(1)<=d2.min(1)+1e-12]
def work(a):
    tag,k,N,method,n,s,hb=a
    if tag not in S.C: S.C[tag]=S.Saved('coef_%s.npz'%tag)
    c=S.C[tag]; md=model(c,P*np.asarray(k),N,method,hb); dk=ws_cell(n,s,c.G/P); E=np.concatenate([evaluate(md,x) for x in np.array_split(dk,max(1,len(dk)//256))])
    lo=E[:,hb-1]; hi=E[:,hb]; i,j,g=lo.argmax(),hi.argmin(),(hi-lo).argmin()
    return md[0][hb-2:hb+2],lo[i],k+dk[i],hi[j],k+dk[j],(hi-lo)[g],k+dk[g],np.abs(np.diagonal(md[1],axis1=1,axis2=2)[:,hb-1:hb+1])
def main():
    import fc_runscan as RS
    tag,N,me,n,s,hb=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]); c=S.Saved('coef_%s.npz'%tag); B=c.G/P
    x,w=RS.irreducible(n,c.A); assert w.sum()==n**3; ks=np.array([S.red(y@B) for y in x]); nsub=len(ws_cell(n,s,B)); t=time.time(); out=[]; idx=[]
    print(tag,N,me,'mesh',n,'->',len(ks),'centres x',nsub,'sub-points =',len(ks)*nsub,flush=True); order=np.random.default_rng(5).permutation(len(ks))
    with mp.Pool(S.fl.NPROC) as p:
        for a,r in enumerate(p.imap(work,[(tag,ks[i],N,me,n,s,hb) for i in order],chunksize=2)):
            out.append(r); idx.append(order[a])
            if a%100==99 or a==len(ks)-1:
                W=np.array([o[0] for o in out]); lo=np.array([o[1] for o in out]); hi=np.array([o[3] for o in out]); dg=np.array([o[5] for o in out]); f=lambda a,b:200*(b-a)/(a+b)
                print('%5d %4.0f s | mesh points only: %.5f %.5f gap %.3f %% | with sub-points: %.5f %.5f gap %.3f %% | smallest direct gap %.5f'%(a+1,time.time()-t,W[:,1].max(),W[:,2].min(),f(W[:,1].max(),W[:,2].min()),lo.max(),hi.min(),f(lo.max(),hi.min()),dg.min()),flush=True)
                np.savez(S.fl.D+'kp_%s.npz'%tag,k=ks[idx],W=W,lo=lo,klo=np.array([o[2] for o in out]),hi=hi,khi=np.array([o[4] for o in out]),dg=dg,kdg=np.array([o[6] for o in out]),N=N,method=me,mesh=n)
if __name__=='__main__': main()
