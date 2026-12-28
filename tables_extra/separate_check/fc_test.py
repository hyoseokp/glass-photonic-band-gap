# Tests of the solver against known answers.
import fc_lib as fl, numpy as np, time
from scipy.optimize import brentq
P=2*np.pi
# 2. layers normal to [001] in a simple cubic cell; exact bands from the transfer matrix, both polarisations
class Layers(fl.Crystal):
    def __init__(s,R,w,M=128,mm=30):
        s.A=np.eye(3); s.R=R; x=fl.grid_c(M)[2]; x=x-np.rint(x); L=w/2-abs(x); g=np.stack([0*x,0*x,-np.sign(x)+(x==0)]); 
        f=fl.plane_frac(L,g/M); s.w=w; s.finish(f,L,g,M,mm,.06)
def exact(R,w,k,nb):
    out=[]; r=range(-4,5)
    for i in r:
        for j in r:
            kp=np.hypot(k[0]+P*i,k[1]+P*j)
            for pol in (0,1):
                def F(E):
                    a=np.sqrt(complex(R*E-kp**2)); b=np.sqrt(complex(E-kp**2)); d1=w; d2=1-w
                    p=(a/b) if pol==0 else (a/b/R)
                    return (np.cos(a*d1)*np.cos(b*d2)-.5*(p+1/p)*np.sin(a*d1)*np.sin(b*d2)).real-np.cos(k[2])
                E=np.linspace(kp**2/R+1e-6,170,6001)+1e-7; v=np.array([F(x) for x in E])
                for q in np.flatnonzero(v[:-1]*v[1:]<0): out.append(brentq(F,E[q],E[q+1],xtol=1e-10))
    return np.sort(out)[:nb]
def main():
    # 1. uniform medium in the bcc cell: exact |k+G|^2/R, each twice
    class Uni(fl.Crystal):
        def __init__(s,R): s.A=fl.A_BCC; s.R=R; M=32; z=np.zeros((M,)*3); s.finish(z+1,z+.3,np.stack([z+.6,z+.8,z]),M,15,.06)
    u=Uni(2.3104); k=P*np.array([.13,.21,.34]); m=u.waves(k,300); ex=np.repeat(np.sort(((k+m@u.G)**2).sum(1))/2.3104,2)
    for me in ('hcs','direct','fff'): print('uniform',me,'max rel. error of 200 bands %.1e'%abs(u.bands(k,300,me,1,200)/ex[:200]-1).max())
    k=P*np.array([.13,.21,.34]); la=Layers(2.3104,.38); ex=exact(2.3104,.38,k,60)
    for me in ('hcs','direct','fff'):
        for N in (300,600,1200):
            e=la.bands(k,N,me,1,60); d=e/ex-1; print('layers R=2.31 %-6s N=%4d: rel. error bands 1-60: mean %+.2e  max |%.2e|'%(me,N,d.mean(),abs(d).max()),flush=True)
    # 3. diamond lattice of air spheres, eps 13, r=.325a: published gap 29.6 % (Joannopoulos et al., Photonic Crystals, ch. 6), bands 2-3
    #    diamond lattice of dielectric spheres, eps 11.56, r=.25a: 10.6 % (MPB manual), bands 2-3
    b=[[0.125]*3,[-0.125]*3]; Gm,X,W,K,L,U=[P*np.array(x,float) for x in ([0,0,0],[0,1,0],[.5,1,0],[.75,.75,0],[.5,.5,.5],[.25,1,.25])]
    path=[X,U,L,Gm+1e-3,W,K]; ks=[p+(q-p)*t for p,q in zip([X,U,L,Gm+1e-3,X,W],[U,L,Gm+1e-3,X,W,K]) for t in np.linspace(0,1,6)]
    for name,r,ein,eout,ref in (('air spheres eps 13 r .325',.325,1,13,29.6),('spheres eps 11.56 r .25',.25,11.56,1,10.6)):
        s=fl.Spheres(fl.A_FCC,b,r,ein,eout)
        for me in ('hcs','fff','direct'):
            for N in (150,300,600) if me!='direct' else (600,):
                e=np.array([s.bands(k,N,me,1,4) for k in ks])/s.scale; w=np.sqrt(e)/P; lo,hi=w[:,1].max(),w[:,2].min()
                print('diamond %s %-6s N=%4d fill(solid) %.4f edges %.4f %.4f gap(freq) %.2f %% (published %.1f)'%(name,me,N,s.fill,lo,hi,200*(hi-lo)/(hi+lo),ref),flush=True)
if __name__=='__main__': main()
