# Whole-zone scan: bands n-1..n+2 with group velocities at many k-points, CHECK_PROCS (default 8) processes with one thread each.
import os, sys
os.environ["OMP_NUM_THREADS"]=os.environ["MKL_NUM_THREADS"]=os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, time, multiprocessing as mp
import fc_lib as fl
from fc_lib import Saved
P=2*np.pi
def solve(c,k,N,method,dtype=np.complex64,nb=(1,2),m=None):
    """E (units k_n^2) of the bands n-nb0 .. n+nb1 and dE/dk (k in units 2 pi/a)."""
    k=np.asarray(k,float); m=c.waves(k,N) if m is None else m; eta=c.eta(m,method,dtype); H=c.ham(k,m,method,dtype,eta)
    w,Z=fl.sla.eigh(H,subset_by_index=[c.n-1-nb[0],c.n-1+nb[1]],driver='evr',overwrite_a=True,check_finite=False)
    q=k+m@c.G; qn=np.linalg.norm(q,axis=1); qh=np.where(qn[:,None]>1e-9,q/np.maximum(qn,1e-9)[:,None],np.array([[0,0,1.]]))     # same basis as ham()
    a=np.where(np.abs(qh[:,[2]])<0.9,np.array([[0,0,1.]]),np.array([[1.,0,0]])); u=np.cross(a,qh); u/=np.linalg.norm(u,axis=1)[:,None]; v=np.cross(qh,u)
    M=len(m); g=[]
    for j in range(Z.shape[1]):
        d=Z[:M,j,None]*u+Z[M:,j,None]*v            # direction of D; D = |q| d ; H = d x qh  (so that q x H = |q| d)
        De=qn[:,None]*d; Hf=np.cross(d,qh)
        if isinstance(eta,dict): Ef=np.stack([sum(eta[min(a,b),max(a,b)]@De[:,b] for b in range(3)) for a in range(3)],1)
        else: Ef=eta@De
        g.append(2*np.real(np.cross(Hf,np.conj(Ef)).sum(0)))
    return w/c.kn2, np.array(g)*P/c.kn2
C={}
def work(a):
    tag,k,N,method=a
    if tag not in C: C[tag]=Saved('coef_%s.npz'%tag)
    return solve(C[tag],P*np.asarray(k),N,method)
def red(k):
    """Bring k (units 2pi/a) to the first zone of the bcc lattice."""
    k=np.asarray(k,float); x=np.stack(np.meshgrid(*[np.arange(-2,3)]*3,indexing='ij'),-1).reshape(-1,3); x=x[x.sum(1)%2==0]
    d=k[None]-x; return d[np.argmin((d**2).sum(1)-1e-9*(d@np.array([1,.1,.01])))]
