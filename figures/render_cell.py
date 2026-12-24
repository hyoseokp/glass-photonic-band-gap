"""Picture of one cubic cell of a final crystal, drawn on the CPU from the design file (parallel rays, first hit of the surface): python figures/render_cell.py crystals/silica_1.444.json OUT.png [PX]
The corners of the cube in pixels go to OUT.json, for the labels."""
import json,sys,time,numpy as np,scipy.fft as sf
from scipy.ndimage import map_coordinates
from PIL import Image
nm,O=sys.argv[1:3];W=int(sys.argv[3]) if len(sys.argv)>3 else 1400;SS=2;N=240;t0=time.time()
d=json.load(open(nm));h=np.array(d['hkl']);c=np.array(d['re'])+1j*np.array(d['im'])
def grid(c,y0=0.):
    Z=np.zeros((N,)*3,complex);np.add.at(Z,tuple((h%N).T),c);np.add.at(Z,tuple(((-h)%N).T),c.conj());Z[0,0,0]+=y0;return (sf.ifftn(Z,workers=4)*N**3).real.astype(np.float32)
L=grid(c,d['y0']);G=[grid(c*2j*np.pi*h[:,i]) for i in range(3)];smp=lambda F,p:map_coordinates(F,(p*N).T,order=1,mode='grid-wrap')
f=np.array([.5,.5,.5]);v=f-np.array([3.1,-2.2,2.]);v/=np.linalg.norm(v);r=np.cross(v,[0,0,1.]);r/=np.linalg.norm(r);u=np.cross(r,v);S=.92;w=W*SS
x=(np.arange(w)+.5)/w*2*S-S;X,Y=np.meshgrid(x,-x);P=f+X.reshape(-1,1)*r+Y.reshape(-1,1)*u-3*v
with np.errstate(divide='ignore'):a=(0-P)/v;b=(1-P)/v
lo,hi=np.minimum(a,b),np.maximum(a,b);t1=lo.max(1);t2=hi.min(1);on=np.nonzero(t2>t1+1e-6)[0];ax=lo.argmax(1)
C=np.ones((w*w,3),np.float32);t=t1[on]+1e-5;e=t2[on];q=smp(L,P[on]+t[:,None]*v)>0
face=np.array([[31,59,99],[38,70,115],[45,82,130]],np.float32)/255;C[on[q]]=face[ax[on[q]]]             # cut faces, a slightly different shade on each side
i=on[~q];t=t[~q];e=e[~q];st=1/360;last=smp(L,P[i]+t[:,None]*v)
lt=np.array([.35,-.55,.76]);lt/=np.linalg.norm(lt);base=np.array([91,155,213],np.float32)/255
while len(i):
    t=t+st;k=t<e;i,t,e,last=i[k],t[k],e[k],last[k]
    if not len(i):break
    n=smp(L,P[i]+t[:,None]*v);m=n>0
    if m.any():
        tt=t[m]-st*n[m]/(n[m]-last[m]);p=P[i[m]]+tt[:,None]*v;g=-np.stack([smp(z,p) for z in G],1);g/=np.linalg.norm(g,axis=1,keepdims=True)
        dep=tt-t1[i[m]];di=np.clip(g@lt,0,1);hv=lt-v;hv/=np.linalg.norm(hv);sp=np.clip(g@hv,0,1)**30;br=(.36+.74*di)*np.exp(-.55*dep);C[i[m]]=np.clip(base*br[:,None]+.18*sp[:,None]*np.exp(-.55*dep)[:,None],0,1)
    k=~m;i,t,e,last=i[k],t[k],e[k],n[k]
C=C.reshape(w,w,3).reshape(W,SS,W,SS,3).mean((1,3));Image.fromarray((C*255+.5).astype(np.uint8)).save(O)
co={''.join(map(str,q)):[float(((np.array(q)-f)@r+S)/(2*S)*W),float((S-(np.array(q)-f)@u)/(2*S)*W)] for q in np.ndindex(2,2,2)};json.dump(co,open(O.replace('.png','.json'),'w'));print(nm,'solid share %.4f'%(L>0).mean(),'%.0f s'%(time.time()-t0))
