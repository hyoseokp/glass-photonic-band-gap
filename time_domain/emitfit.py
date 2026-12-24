"""Radiated power against frequency from the files of emit.py: python emitfit.py FILE.npz [REFERENCE.npz]
E(t) = sum of A cos(w t) for a unit kick, so the cosine transform of the response, cut off with a Gaussian exp(-t^2/2T^2), is the local density of states convolved with a Gaussian of width 1/T: no floor and no side lobes.
The field in the middle of a step (mean before and after the kick) belongs to the current of that step."""
import json,sys
import numpy as np
def spectrum(E,J,dt,f0,f,end=1e-5,flat=.05,edge=.11,skip=60):
    """f in units of f0. Returns power per squared current (arbitrary units), width (sigma) of the Gaussian in units of f0"""
    n=len(E);e=np.asarray(E,float);e=.5*(e+np.r_[0.,e[:-1]]);m=2**int(np.ceil(np.log2(2*n)));F=np.fft.fftfreq(m,dt)/f0;u=np.clip((edge-abs(F-1))/(edge-flat),0,1);B=np.where(u>0,np.exp(-np.where(u>0,1/np.maximum(u,1e-9),0))/(np.exp(-np.where(u>0,1/np.maximum(u,1e-9),0))+np.exp(-1/np.maximum(1-u,1e-9))),0.)
    X,Y=np.fft.fft(e,m),np.fft.fft(J,m);y=np.fft.ifft(np.where(B>0,X*B/np.where(B>0,Y,1),0));t=np.r_[np.arange(m-m//2),np.arange(-(m//2),0)]*dt;T=(n*dt-skip/f0)/(2*np.log(1/end))**.5;y=y*np.exp(-.5*(t/T)**2);k=(abs(t)<n*dt-skip/f0);y,t=y[k],t[k]
    return np.array([(y@np.exp(-2j*np.pi*f0*v*t)).real for v in np.atleast_1d(f)])*dt,1/(2*np.pi*T*f0)
def read(p,f,**k):
    z=np.load(p);i=json.loads(str(z['info']));s,w=spectrum(z['E'],z['J'],i['dt'],i['f0'],f,**k);return s,w,i
if __name__=='__main__':
    f=np.linspace(.985,1.015,31);s,w,i=read(sys.argv[1],f);print(i,'resolution (sigma) %.1e'%w);o=read(sys.argv[2],f)[0] if sys.argv[2:] else np.ones(len(f))
    for a,b in zip(f,s/o):print('%.4f %+.4e'%(a,b))
