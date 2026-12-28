# Final version of the second solver against the exact bands of the layered crystal (eps 2.3104/1, oblique k); up to 4 single-thread processes
import os; os.environ["OMP_NUM_THREADS"]="1"
import fc_it as I, fc_lib as fl, numpy as np, time, multiprocessing as mp
from fc_test import Layers, exact
P=2*np.pi; k=P*np.array([.13,.21,.34])
def work(a):
    n,M=a; c=Layers(2.3104,.38,64,30); c.n=n; c.kn2=1.; x=fl.grid_c(M)[2]; x=x-np.rint(x); L=.19-abs(x); gr=np.stack([0*x,0*x,-np.sign(x)+(x==0)])
    g=I.Grid(M,np.eye(3),2.3104,0,fl.plane_frac(L,gr/M),gr); return n,M,I.bands(g,k,I.inner(c,k,400,'fff',None,4),4,2e-4,16)[0]
if __name__=='__main__':
    ex=exact(2.3104,.38,k,70)
    with mp.Pool(min(4,fl.NPROC)) as p: r={(n,M):e for n,M,e in p.imap_unordered(work,[(n,M) for M in (64,48,40,32) for n in (40,50)],chunksize=1)}
    for n in (40,50):
        d={M:r[n,M]/ex[n-4:n+4]-1 for M in (32,40,48,64)}
        for M in d: print('bands %d-%d M=%d rel. error'%(n-3,n+4,M),' '.join('%+.1e'%x for x in d[M]))
        print('   extrapolated 1/M^2 from 48,64 :',' '.join('%+.1e'%x for x in (d[64]*64**2-d[48]*48**2)/(64**2-48**2)),flush=True)
