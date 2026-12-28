# f1400: dense fff at the 4+4 best k-points (index-exact), 1350-3000 waves; f1400 and f1444 near Gamma with the second solver and 12 bands. CHECK_PROCS (default 8) single-thread processes.
import os
os.environ["OMP_NUM_THREADS"]=os.environ["MKL_NUM_THREADS"]=os.environ["OPENBLAS_NUM_THREADS"]="1"
import json, time, numpy as np, multiprocessing as mp
import fc_it as I, fc_lib as fl
from fc_big import edge
from fc_lib import Saved
P=2*np.pi
def work(a):
    kind,tag,x,L=a; c=Saved('coef_%s.npz'%tag); k=np.array(x['k'],float); t=time.time(); out=[]
    if kind=='dense':
        mid=(x['ref'][1]+x['ref'][2])/2
        for N in L:
            e=edge(c,k,N,'fff',mid); mid=(e[0]+e[1])/2; out.append(dict(kind=kind,tag=tag,edge=x['edge'],k=x['k'],N=N,E=[e[0],e[1]])); print('dense  %s %s N=%d k=%s E_n %.6f E_n+1 %.6f  %.0f s'%(tag,x['edge'],N,np.round(k,4).tolist(),e[0],e[1],time.time()-t),flush=True)
    else:
        inn=I.inner(c,P*k,1000,'fff',None,6); X=None; print('dense bands n-5..n+6 at 1000 waves',tag,np.round(k,4).tolist(),np.round(inn[1]/c.kn2,5).tolist(),flush=True)
        for M in L:
            g=I.Grid.crystal(tag[:5],M); e,err,it,X=I.bands(g,P*k,inn,6,1e-5,14,X,keep=True); out.append(dict(kind=kind,tag=tag,edge=x['edge'],k=x['k'],M=M,all=e.tolist())); print('second %s M=%d k=%s bands %s err %.0e it %d %.0f s'%(tag,M,np.round(k,4).tolist(),np.round(e,5).tolist(),err,it,time.time()-t),flush=True)
    return out
if __name__=='__main__':
    tk=json.load(open(fl.D+'tk_f1400b.json')); ref={(x['edge'],tuple(x['k'])):x['E'] for x in json.load(open(fl.D+'ref_f1400b.json'))}
    for x in tk: x['ref']=ref[x['edge'],tuple(x['k'])]
    G=[x for x in tk if np.linalg.norm(x['k'])<.01][0]
    jobs=[('second','f1400b',G,(48,64,96)),('second','f1444b',dict(edge='lower',k=[0.,0.,0.]),(48,64,96))]+[('dense','f1400b',x,(1350,2100,3000)) for x in tk]
    with mp.Pool(fl.NPROC) as p: r=[z for o in p.imap_unordered(work,jobs,chunksize=1) for z in o]
    json.dump(r,open(fl.D+'final.json','w'))
    for N in (1350,2100,3000):
        lo=max(z['E'][0] for z in r if z.get('N')==N and z['edge']=='lower'); hi=min(z['E'][1] for z in r if z.get('N')==N and z['edge']=='upper'); print('==> f1400 fff N=%d lower %.6f upper %.6f gap %.4f %%'%(N,lo,hi,200*(hi-lo)/(hi+lo)))
    print('==> finished')
