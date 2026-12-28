# python fc_top2.py it.json out.json M m : the m best k-points of each edge from the grid M
import json,sys
from fc_lib import D; r=[x for x in json.load(open(D+sys.argv[1])) if x['M']==int(sys.argv[3])]; m=int(sys.argv[4]); out=[]
for e,i,s in (('lower',0,-1),('upper',1,1)):
    q=sorted([x for x in r if x['edge']==e],key=lambda x:s*x['E'][i]); print(e,['%.5f'%x['E'][i] for x in q]); out+=[dict(edge=e,k=x['k'],E=[0,x['E'][0],x['E'][1],1]) for x in q[:m]]
json.dump(out,open(D+sys.argv[2],'w'))
