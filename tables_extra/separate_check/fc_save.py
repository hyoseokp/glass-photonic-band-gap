# python fc_save.py [tags] : Fourier coefficients on a grid of 256^3 points, coef_<tag>.npz (60 MB each); tags f152b f1444b f1400b f1444ch
import os; os.environ.setdefault("OMP_NUM_THREADS","2")
import fc_lib as fl, numpy as np, json, time
import sys
def save(name,tag,**kw):
    c=fl.Crystal(name,**kw); np.savez(fl.D+'coef_%s.npz'%tag,A=c.A,R=c.R,n=c.n,fill=c.fill,mm=c.mm,f=c.f,**{'N%d%d'%k:v for k,v in c.N.items()}); print(tag,kw.keys(),'fill %.6f'%c.fill,flush=True); return c
t=time.time(); lv=fl.Level('f152')
for M in (96,128,192): L,g=lv.grid(M,mean=True); print('f152 M',M,'fill with voxel mean %.6f'%fl.plane_frac(L,g/M).mean(),flush=True)
ch=fl.channels(); tags=sys.argv[1:] or ['f152b','f1444b','f1400b','f1444ch']
for tag in tags:
    if tag=='f1444ch': save('f1444',tag,channels=ch)
    else: save(tag[:-1],tag)
print('time',time.time()-t)
if 'f1444ch' in tags: l2,_=fl.channel_level(ch,192); L=lv.__class__('f1444').grid(192,False); print('solid removed by channels (M=192): %.6f of the cell; channel volume %.6f'%(((L>0)&(l2<=0)).mean(),(l2<=0).mean()))
