"""Both programs at one Bloch vector with small sizes (a test, not the numbers of the table).

python compare.py                                  silica crystal, k = (-0.0779,-0.3982,0.3989) 2pi/a
python compare.py f1400 0.6133 0.386 0.4051        f152, f1444 or f1400 and k in 2pi/a
"""
import os, sys, time
for _v in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ.setdefault(_v,"2")
import numpy as np
import fc_lib as fl, fc_it as I
name=sys.argv[1] if len(sys.argv)>1 else 'f1444'
k=2*np.pi*np.array([float(x) for x in sys.argv[2:5]] if len(sys.argv)>4 else [-0.0779,-0.3982,0.3989])
t=time.time(); c=fl.Crystal(name,M=128,mm=40); n=c.n; print('%s, bands %d..%d, energies in (c0 kn)^2; volume fraction %.4f'%(name,n-1,n+2,c.fill))
for N in (500,1000):
    for me in ('fff','hcs'): print('plane waves %5d %s  '%(N,me),np.round(c.bands(k,N,me,n-1,n+2)/c.kn2,5),' %.0f s'%(time.time()-t),flush=True)
inn=I.inner(c,k,500,'fff',None,3); X=None; r={}
for M in (32,48):
    g=I.Grid.crystal(name,M); e,err,it,X=I.bands(g,k,inn,3,1.2e-5,14,X,keep=True); r[M]=e[1:5]; print('grid %d (%d waves)     '%(M,g.N),np.round(r[M],5),' %.0f s'%(time.time()-t),flush=True)
print('grid, limit 1/M^2     ',np.round((r[48]*48**2-r[32]*32**2)/(48**2-32**2),5))
