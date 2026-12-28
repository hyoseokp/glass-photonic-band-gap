# python fc_top.py big.json tag method out.json m : from the largest N where all candidates were computed, keep the m best per edge (energies linearly extrapolated in 1/N from the last two N)
import json,sys
from fc_lib import D; r=[x for x in json.load(open(D+sys.argv[1])) if x['tag']==sys.argv[2] and x['method']==sys.argv[3]]; m=int(sys.argv[5])
ks={}; 
for x in r: ks.setdefault((x['edge'],tuple(x['k'])),{})[x['N']]=x['E']
full=sorted(N for N in {x['N'] for x in r} if all(N in v for v in ks.values())); a,b=full[-2:]; out=[]
for e,i,s in (('lower',0,-1),('upper',1,1)):
    q=[]
    for (ed,k),v in ks.items():
        if ed!=e: continue
        ex=[(b*v[b][j]-a*v[a][j])/(b-a) for j in (0,1)]; q.append((s*ex[i],k,v[b],ex))
    q.sort(); print(e,'extrapolated from N=%d,%d:'%(a,b),['%.5f'%(s*x[0]) for x in q])
    out+=[dict(edge=e,k=list(k),E=[0,E[0],E[1],1]) for _,k,E,ex in q[:m]]
json.dump(out,open(D+sys.argv[4],'w'))
