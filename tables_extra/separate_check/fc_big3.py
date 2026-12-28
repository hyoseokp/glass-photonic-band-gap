# python fc_big3.py tag cand.json out.json M1,M2,.. nlow nup : as fc_big2.py, but CHECK_PROCS (default 8) single-thread processes, one k-point each
import os
os.environ["OMP_NUM_THREADS"]=os.environ["MKL_NUM_THREADS"]=os.environ["OPENBLAS_NUM_THREADS"]="1"
import sys, json, time, numpy as np, multiprocessing as mp
import fc_it as I, fc_lib as fl
from fc_lib import Saved
P=2*np.pi
def work(a):
    tag,name,x,Ms=a; c=Saved('coef_%s.npz'%tag); k=P*np.array(x['k']); inn=I.inner(c,k,1000,'fff',None,3); X=None; out=[]
    for M in Ms:
        t=time.time(); g=I.Grid.crystal(name,M); e,rn,it,X=I.bands(g,k,inn,3,1.2e-5,14,X,keep=True); out.append(dict(tag=tag,k=x['k'],edge=x['edge'],M=M,N=g.N,E=[float(e[2]),float(e[3])],all=e.tolist(),res=float(rn),sec=time.time()-t))
    return out
if __name__=='__main__':
    tag,cf,out,Ms,nl,nu=sys.argv[1:7]; name=tag[:5] if tag[:5]!='f152b' else 'f152'; r=json.load(open(fl.D+cf)); sel=[]; Ms=list(map(int,Ms.split(',')))
    for e,key,m in (('lower',lambda x:-x['E'][1],int(nl)),('upper',lambda x:x['E'][2],int(nu))):
        q=[]
        for x in sorted([x for x in r if x['edge']==e],key=key):
            if all(abs(x['E'][1]-y['E'][1])+abs(x['E'][2]-y['E'][2])>1e-5 for y in q): q.append(x)
        sel+=q[:m]
    res=json.load(open(fl.D+out)) if os.path.exists(fl.D+out) else []; t=time.time()
    with mp.Pool(fl.NPROC) as p:
        for o in p.imap_unordered(work,[(tag,name,x,Ms) for x in sel],chunksize=1):
            for z in o:
                res.append(z); print('%-7s %-5s M=%3d k=%-26s E %.6f %.6f | %.6f %.6f  err %.0e  %.0f s (total %.0f)'%(tag,z['edge'],z['M'],np.round(z['k'],4).tolist(),*z['all'][1:5],z['res'],z['sec'],time.time()-t),flush=True)
            json.dump(res,open(fl.D+out,'w'))
    print('==> done %s'%Ms,flush=True)
