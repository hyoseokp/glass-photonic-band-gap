# python fc_big2.py tag cand.json out.json M1,M2,.. nlow nup [channels] : band edges with the iterative solver on growing grids
import os
for _v in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ.setdefault(_v,"8")
import sys, json, time, numpy as np
import fc_it as I, fc_lib as fl
from fc_lib import Saved
P=2*np.pi
def main():
    tag,cf,out,Ms,nl,nu=sys.argv[1:7]; ch=fl.channels() if len(sys.argv)>7 else None; name=tag[:5] if tag[:5]!='f152b' else 'f152'; c=Saved('coef_%s.npz'%tag); r=json.load(open(fl.D+cf)); sel=[]
    for e,key,m in (('lower',lambda x:-x['E'][1],int(nl)),('upper',lambda x:x['E'][2],int(nu))):
        q=[]
        for x in sorted([x for x in r if x['edge']==e],key=key):
            if all(abs(x['E'][1]-y['E'][1])+abs(x['E'][2]-y['E'][2])>1e-5 for y in q): q.append(x)
        sel+=q[:m]
    res=json.load(open(fl.D+out)) if os.path.exists(fl.D+out) else []; inn={}; X={}
    for M in map(int,Ms.split(',')):
        t=time.time(); g=I.Grid.crystal(name,M,ch); 
        for i,x in enumerate(sel):
            if any(z['M']==M and z['k']==x['k'] and z['tag']==tag for z in res): continue
            k=P*np.array(x['k']); 
            if i not in inn: inn[i]=I.inner(c,k,1000,'fff',None,3)
            e,rn,it,X[i]=I.bands(g,k,inn[i],3,1.2e-5,14,X.get(i),keep=True); res.append(dict(tag=tag,k=x['k'],edge=x['edge'],M=M,N=g.N,E=[float(e[2]),float(e[3])],all=e.tolist(),res=float(rn)))
            print('%-9s %-5s M=%3d (%7d waves) k=%-26s E %.6f %.6f | %.6f %.6f  err %.0e it %d  %.0f s'%(tag,x['edge'],M,g.N,np.round(x['k'],4).tolist(),*e[1:5],rn,it,time.time()-t),flush=True)
        json.dump(res,open(fl.D+out,'w')); q=[z for z in res if z['M']==M and z['tag']==tag]; lo=max(z['E'][0] for z in q); hi=min(z['E'][1] for z in q)
        print('   ==> %s M=%d fill %.6f (%d k-points): lower %.6f upper %.6f gap %.4f %%  [%.0f s]'%(tag,M,g.fill,len(q),lo,hi,200*(hi-lo)/(hi+lo),time.time()-t),flush=True)
if __name__=='__main__': main()
