"""Whole-zone check of one design with the corrected interface rule, then the FFT-grid solver at the worst points and its limit for a fine grid (error ~ 1/M^2).
python verify2.py FILE LINE|gX|rX OUT.jsonl CUTS KGRIDS RND [M,M,..]     gX: lowest ratio with a stored gap above X; fX: largest stored gap"""
from mp import *
from ff import FF
torch.set_grad_enabled(False);torch.backends.cuda.matmul.allow_tf32=False;F,L,OUT,cuts,NK,rnd=sys.argv[1:7];Ms=[int(v) for v in sys.argv[7].split(',')] if len(sys.argv)>7 else [];l=[]
for x in open(F):
    try:l.append(json.loads(x))
    except ValueError:pass
l=min((x for x in l if x['g']>float(L[1:])),key=lambda x:x['R']) if L[0]=='g' else max(l,key=lambda x:x['g']) if L[0]=='f' else l[int(L)];y=np.array(l['y']);gm=float(l.get('gm') or (1.06 if l['n']>60 else 1.25 if l['n']>20 else 1.6));assert float(l.get('sh') or 0)==100*SH,'SHEAR differs from the design';dev=os.environ.get('DEV','cuda');t=time.time();P=None;E=l['E'];print(l['tag'],'n',l['n'],'R %.4f index %.4f stored gap %.3f %% fill %.3f'%(l['R'],l['R']**.5,100*l['g'],l['fill']),flush=True)
for c in cuts.split(','):
    C=FF(l['lat'],l['n'],l['mode'],cq=float(c),gm=gm,pw=tuple(float(v) for v in os.environ.get('PW','.62,1.42').split(',')),dev=dev);C.sym=Sym(C,l['sg']) if l.get('sg') else None;g,E,P=edges(C,y,l['R'],[int(v) for v in NK.split(',')],E,m=int(os.environ.get('MA','96')),it=12,rnd=int(rnd),seed=7,old=P,raw=8);print(f'corrected rule, cut {c}: {C.Nw} waves, k grids {NK} + {rnd} random, gap {100*g:+.4f} % (energy), mid {E:.5f}, {time.time()-t:.0f}s',flush=True);open(OUT,'a').write(json.dumps(dict(tag=l['tag'],n=l['n'],R=l['R'],rule='FF',cut=float(c),NK=NK,rnd=int(rnd),g=g,E=E,k=P[:int(os.environ.get('NKP','32'))].tolist(),y=l['y'],lat=l['lat'],mode=l['mode'],sg=l.get('sg',''),gm=gm,sh=l.get('sh','')))+'\n');ext=C.ext;del C;torch.cuda.empty_cache()
if Ms:
    k=int(os.environ.get('NKP','32'))//2;P=np.vstack([p[:k] for p in ext])                  # the worst extrema of either edge
    C=Crystal(l['lat'],l['n'],l['mode'],cq=float(os.environ.get('CQM','2.3')),gm=gm,dev=dev,single=False);o=edge_check(C,y,l['R'],P,Ms,OUT,tag=l['tag'])
    if len(Ms)>1:
        a,b=Ms[-2:];e=lambda j:(o[b][j]*b**2-o[a][j]*a**2)/(b**2-a**2);print('limit of the grid solver: edges %.5f %.5f gap %+.4f %% (energy)'%(e(0),e(1),200*(e(1)-e(0))/(e(1)+e(0))),flush=True)
print('VERIFY DONE',f'{time.time()-t:.0f}s',flush=True)
