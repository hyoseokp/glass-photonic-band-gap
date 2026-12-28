# Vectors G/2k0 and |eps_G|/mean of the Fourier components with .85 < |G|/2k0 < 1.05 for the 12-band and the silica crystal (Fig. 2a), compared with data/figures/fourier_components.npz
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/';import sys,numpy as np
sys.path.insert(0,ROOT)
from crystal import load,solid
P=np.load(D+'fourier_components.npz');out={}
for k,f in (('fcc12','other_band_numbers/fcc_12'),('f1444','silica_1.444_G1')):
    d=load(ROOT+'crystals/'+f+'.json');n=192;e=1+(d['index']**2-1)*solid(d,n);m=e.mean();F=(np.abs(np.fft.fftn(e))/n**3/m).ravel();h=np.fft.fftfreq(n,1/n)
    G=np.stack(np.meshgrid(h,h,h,indexing='ij'),-1).reshape(-1,3)/(2*m**.5*d['period_over_wavelength']);q=np.linalg.norm(G,axis=1);i=(q>.85)&(q<1.05)&(F>1e-4);out[k]=np.c_[G[i],F[i]]
    p=P[k];p=p[(p[:,0]>.85)&(p[:,0]<1.05)];s=np.sort(F[i])[::-1];t=np.sort(p[:,1])[::-1];w=F[i]**2;j=min(len(s),len(t));print(k,'pairs',len(s)//2,'against',len(t)//2,'largest %.4f %.4f'%(s[0],t[0]),'largest difference %.5f'%np.abs(s[:j]-t[:j]).max(),'effective number %.1f'%(w.sum()**2/(w**2).sum()/2))
np.savez_compressed(D+'bragg_directions.npz',**out)
