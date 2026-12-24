"""Starts for light from random scalar crystals: many random structures with the threefold axis, a few steps of the scalar wave (half the bands) each, all kept in the order of their scalar gap.
python sstart.py OUT_PREFIX MINUTES LAT N SEED R0 KEEP      writes OUT_PREFIX_00.jsonl (largest scalar gap), _01 ... ; environment as in seq.py (SG, NK, SIT, PW)"""
import json,seq
from seq import *
env=os.environ.get;a=sys.argv;OUT,MIN,lat,n,seed,R0,keep=a[1],float(a[2]),a[3],int(a[4]),int(a[5]),float(a[6]),int(a[7]);t0=time.time();END=t0+60*MIN
torch.set_num_threads(int(env('NT','8')));torch.backends.cuda.matmul.allow_tf32=False;torch.set_grad_enabled(False);dev=env('DEV','cuda');rng=np.random.default_rng(1000+seed);SG=env('SG','R');pw=tuple(float(v) for v in env('PW','.7,1.3').split(','))
S=Crystal(lat,n,'P1',pw=pw,cq=float(env('CQS','1.7' if n>60 else '2')),gm=float(env('GM','1.06' if n>60 else '1.25')),dev=dev,pol=1);S.sym=Sym(S,SG);NK=[int(v) for v in env('NK','4,6').split(',')];m=S.gq/2;o=[];q=0
while time.time()<END:
    z=rng.standard_normal(S.np-1)*np.resize(np.exp(-.5*((m-.96)/.06)**2),S.np-1);y=np.r_[-.35,z/np.linalg.norm(z)+.05*rng.standard_normal(S.np-1)/S.np**.5];y[1:]=S.sym.proj(y[1:]);y[1:]/=np.linalg.norm(y[1:])
    b,s=follow(S,y,R0,NK,os.devnull,END+300,'x',int(env('NBS','8')),int(env('NAS','300')),.15,maxit=int(env('SIT','6')),fix=True,log=lambda *a,**k:None);v=float(b[2] if b else s[2]-1);y=b[1] if b else s[0];o.append((v,q,y));o.sort(key=lambda v:-v[0]);del o[keep:]
    print(f'{lat}{n} scalar start {q}: gap {100*v:+.2f} % at ratio {R0:.2f}, fill {S.fill(y):.2f}, {time.time()-t0:.0f}s',flush=True);q+=1
for i,(v,k,y) in enumerate(o):
    with open(f'{OUT}_{i:02d}.jsonl','w') as f:f.write(json.dumps(dict(tag=f'sc{k}_{100*v:.2f}',lat=lat,n=n,mode='P1',sg=SG,R=R0,g=0.,fill=float(S.fill(y)),y=[float(c) for c in y]))+'\n')
print('RESULT',lat,n,q,'scalar starts, best',[round(100*v[0],2) for v in o],flush=True)
