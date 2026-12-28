"""Start for a stretched lattice: python remap.py IN.jsonl fX OUT.jsonl   (environment SHEAR = the new stretch in %, GM = largest |G| of the level function over 2 k_n; those of the input are taken from its keys sh and gm, 0 and 1.06 if missing)
The design vector is ordered by |G|, which changes with the lattice, so every amplitude is carried over by its integer index. fX = line with the largest stored gap, -1 = last line."""
import sys,json,numpy as np,ho
F,L,O=sys.argv[1:4];l=[json.loads(x) for x in open(F) if x.strip()];l=[x for x in l if 'y' in x];l=max(l,key=lambda x:x['g']) if L=='fX' else l[int(L)]
new=ho.BASIS;S0=ho.stretch(ho.SH);old=float(l.get('sh') or 0)/100;pw=tuple(float(v) for v in (l.get('pw') or '.62,1.42').split(','))
import os;gm=float(os.environ.get('GM','1.06'));C=ho.Crystal(l['lat'],l['n'],l['mode'],cq=max(1.5,2*gm-1),gm=gm,dev='cpu')
ho.BASIS={k:v@np.linalg.inv(S0)@ho.stretch(old) for k,v in new.items()};g0=float(l.get('gm') or 1.06);A=ho.Crystal(l['lat'],l['n'],l['mode'],cq=max(1.5,2*g0-1),gm=g0,dev='cpu');y=np.array(l['y']);assert len(y)==A.np,(len(y),A.np)
a=(y[1:1+A.P]-1j*y[1+A.P:]);a/=np.linalg.norm(a);d={tuple(v):z for v,z in zip(A.G,a)};b=np.array([d.get(tuple(v),0.) for v in C.G],complex);keep=np.linalg.norm(b)
q=np.r_[y[0],b.real,-b.imag];l.update(y=[round(float(v),7) for v in q],sh=os.environ.get('SHEAR',''),gm=gm,tag=l['tag']);open(O,'w').write(json.dumps(l)+'\n');print('stretch %.2f %% -> %.2f %%, amplitudes kept %.5f, pairs %d -> %d'%(100*old,100*ho.SH,keep,A.P,C.P),flush=True)
