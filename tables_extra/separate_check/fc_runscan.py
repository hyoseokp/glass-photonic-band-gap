# python fc_runscan.py tag N method mesh nrandom  -> scan_<tag>.npz : regular mesh (irreducible sixth), random points, points near G,H,N,P
import fc_scan as S, numpy as np, time, sys, multiprocessing as mp
def irreducible(n,A):
    """Regular mesh j/n in primitive reciprocal coordinates reduced by the threefold axis and time reversal."""
    x=np.stack(np.meshgrid(*[np.arange(n)]*3,indexing='ij'),-1).reshape(-1,3); im=[]
    for s in (1,-1):
        for r in range(3): y=(s*np.roll(x,r,axis=1))%n; im.append((y[:,0]*n+y[:,1])*n+y[:,2])
    im=np.array(im); keep=im.min(0)==np.arange(len(x)); w=np.array([len(set(c)) for c in im[:,keep].T]); return x[keep]/n,w
def main():
    tag,N,me,n,nr=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]); c=S.Saved('coef_%s.npz'%tag); B=c.G/S.P
    x,w=irreducible(n,c.A); assert w.sum()==n**3; ks=[S.red(y@B) for y in x]; kind=['mesh']*len(ks); rng=np.random.default_rng(7)
    ks+=[S.red(y@B) for y in rng.random((nr,3))]; kind+=['random']*nr
    for nm,p in (('Gamma',[0,0,0]),('H',[0,0,1]),('N',[.5,.5,0]),("N'",[.5,-.5,0]),('P',[.5,.5,.5])):
        for r in (0,.01,.03):
            for d in ([1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,-1,0],[1,1,-1]) if r else ([1,0,0],):
                d=np.array(d)/np.linalg.norm(d); ks.append(np.array(p,float)+(r+1e-4)*d); kind.append(nm)
    print(tag,N,me,'mesh',n,'->',len(x),'irreducible;',len(ks),'k-points',flush=True); t=time.time(); W=np.zeros((len(ks),4)); G=np.zeros((len(ks),4,3)); done=np.zeros(len(ks),bool)
    order=rng.permutation(len(ks))
    with mp.Pool(S.fl.NPROC) as p:
        for a,(w_,g_) in enumerate(p.imap(S.work,[(tag,ks[i],N,me) for i in order],chunksize=4)):
            i=order[a]; W[i]=w_; G[i]=g_; done[i]=True
            if a%200==199 or a==len(ks)-1:
                lo=W[done,1].max(); hi=W[done,2].min(); print('%5d k  %.0f s  lower edge %.5f upper %.5f gap %.3f %%'%(a+1,time.time()-t,lo,hi,200*(hi-lo)/(hi+lo)),flush=True)
                np.savez(S.fl.D+'scan_%s.npz'%tag,k=np.array(ks),kind=np.array(kind),W=W,G=G,done=done,N=N,method=me,mesh=n)
if __name__=='__main__': main()
