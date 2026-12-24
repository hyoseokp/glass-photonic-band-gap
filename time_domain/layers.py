"""Test of slab.py against the exact transmission of a layered slab (index 1.52 and air, equal layers): each plane wave, mean of both polarisations.
python layers.py run F N MX,MY L PERIODS     period of the layers = F wavelengths, L periods; one run -> data/layers_*.npz (L = 0: reference)
python layers.py fit F N MX,MY L PERIODS     comparison"""
import slab;from slab import *
torch.set_num_threads(2);R=2.3104
def layers(d,N,dev):q=np.r_[2/(1+R),np.full(N//2-1,1/R),2/(1+R),np.ones(N//2-1)]**.5;w=np.r_[np.full(N//2,R),np.ones(N//2)]**-.5;return [torch.tensor(v,dtype=torch.float32)[:,None,None].expand(N,N,N) for v in (q,q,w)],.5
def exact(f,k,L):
    """k = lateral wave number (cycles), mean of the transmissions of both polarisations"""
    o=0
    for pol in 'sp':
        M=np.eye(2,dtype=complex);y=lambda e:np.sqrt(e*f*f-k*k+0j)/(e if pol=='p' else 1)
        for e in [R,1.]*L:p=2*np.pi*np.sqrt(e*f*f-k*k+0j)*.5;M=M@np.array([[np.cos(p),1j*np.sin(p)/y(e)],[1j*np.sin(p)*y(e),np.cos(p)]])
        g=y(1.);o+=.5*abs(2*g/(g*(M[0,0]+M[0,1]*g)+M[1,0]+M[1,1]*g))**2
    return o
slab.cell=layers;job,F,N,m,L,T=sys.argv[1:7];F,N,L,T=float(F),int(N),int(L),float(T);m=tuple(int(v) for v in m.split(','));d=dict(a=1.,f0=F,eps=R);name=lambda L:f"data/layers_{F}_{N}_{m[0]}_{m[1]}_{L}_{int(T)}.npz"
if job=='run':
    f,S,i=run(d,N,m,L,T,0,os.environ.get('DEV','cuda'),nf=31,band=.03,both=True);np.savez(name(L),f=f,T=S[0],B=S[1],info=json.dumps(i));print(json.dumps(i))
else:
    A,E=np.load(name(L)),np.load(name(0));f=A['f'];b=E['T'];q=A['T']/np.where(b>.1*b.max((1,2),keepdims=True),b,np.nan);n=[(v-1)//2 for v in b.shape[1:]];w=[]
    for i in range(-n[0],n[0]+1):
        for j in range(-n[1],n[1]+1):
            k=np.hypot(i/m[0],j/m[1]);z=q[:,i+n[0],j+n[1]]
            if np.isfinite(z).all():x=np.array([exact(v,k,L) for v in f]);r=np.log10(z/x);w.append((k/F,abs(z-x).max(),z[15],x[15],r.mean(),r.std()))
    for v in sorted(w):print('sin(theta) %.3f: largest error of T %.4f; T at f0 %.3e, exact %.3e; log10 of the ratio %+.3f +- %.3f'%v)
    s=[A[v].sum((1,2)) for v in 'TB'];print('flux before / behind the slab - 1: at f0 %.1e, largest %.1e; late field %.1e'%(s[1][15]/s[0][15]-1,abs(s[1]/s[0]-1).max(),json.loads(str(A['info']))['late']))
