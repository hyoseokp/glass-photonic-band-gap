"""Sum of the parts of a covering: python covering_sum.py out/NAME PARTS"""
import sys,json,os
N,P=sys.argv[1],int(sys.argv[2]);d=[]
for i in range(P):
    f=f'{N}_{i}.json'
    if os.path.exists(f):d.append(json.load(open(f)))
bad=[x['part'] for x in d if not x['done']];x=d[0];same=all((y['E0'],y['cut'],y['tag'],y['waves'])==(x['E0'],x['cut'],x['tag'],x['waves']) for y in d);lo,hi=max(y['lo'] for y in d),min(y['hi'] for y in d);ok=len(d)==P and not bad and same
print(('COVERED (all %d parts): no frequency at w0 for any Bloch vector'%P) if ok else 'NOT COMPLETE: %d of %d parts there, open %s'%(len(d),P,bad),'|',x['tag'],'n',x['n'],'index %.4f'%x['R']**.5,'cut',x['cut'],'waves',x['waves'],'| w0^2 %.6f, levels at the centres E %.6f %.6f = %.4f %%'%(x['E0'],lo,hi,100*(hi-lo)/x['E0']),'|',sum(y['points'] for y in d),'points,',sum(y['small'] for y in d),'small cubes, finest 1/%d, smallest margin %.1e, residual up to %.1e, volume %.4f, longest part %.0f s'%(max(y['finest'] for y in d),min(y['margin'] for y in d),max(y['residual'] for y in d),sum(y['volume'] for y in d),max(y['seconds'] for y in d)))
json.dump(dict(done=ok,parts=P,lo=lo,hi=hi,points=sum(y['points'] for y in d),**{k:x[k] for k in ('tag','n','R','cut','waves','E0','eta','levels')}),open(N+'_all.json','w'))
