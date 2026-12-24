"""Band edges of the opened crystal at the extremal k-points of the unchanged one, FFT grids: CHAN=channels.json python edge12.py FILE.jsonl VER.jsonl OUT.jsonl M,M [NK]"""
import sys,os,time
from mp import *
from rd import read
F,V,O,M=sys.argv[1:5];nk=int(sys.argv[5]) if len(sys.argv)>5 else 12;t=time.time()
d=max((x for x in read(F) if 'y' in x),key=lambda x:x['g']);v=[x for x in read(V) if x.get('M')==64][-1];lo,hi,k=map(np.array,(v['lo'],v['hi'],v['k']));o=np.argsort(np.minimum((lo.max()-lo)/lo.max(),(hi-hi.min())/hi.min()))[:nk]
torch.set_grad_enabled(False);gm=float(d.get('gm') or 1.06);C=Crystal(d['lat'],d['n'],d['mode'],cq=max(2.0,gm+.1),gm=gm,dev=os.environ.get('DEV','cuda'))
r=edge_check(C,np.array(d['y']),d['R'],k[o],[int(m) for m in M.split(',')],O,log=print,tag='channels '+os.path.basename(os.environ.get('CHAN','none')));print('EDGE12 DONE',r,'%.0f s'%(time.time()-t),flush=True)
