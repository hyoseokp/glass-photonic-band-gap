"""Vectors G/2k0 and |eps_G|/<eps> of the Fourier components with |G| <= 2k0(1+D) at index 1.444 for the crystals with 12 and 208 bands (Fig. 2(a)) -> data/figures/bragg_directions.npz"""
import os,sys,numpy as np
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';sys.path.insert(0,ROOT)
from crystal import load,level
out={};M=192
for k,f,z,R in (('n12','other_band_numbers/fcc_12',4,1.172603),('n208','silica_1.444_G1',2,1.037749)):    # z primitive cells per cubic cell, D=2(R-1)/(R+1) (figures/estimate.py)
    d=load(ROOT+f'crystals/{f}.json');D=2*(R-1)/(R+1);e=np.where(level(d,M)>0,1.444**2,1.);F=(abs(np.fft.fftn(e))/e.size/e.mean()).ravel();h=np.fft.fftfreq(M,1/M)
    G=np.stack(np.meshgrid(h,h,h,indexing='ij'),-1).reshape(-1,3)/2/(3*d['bands_below_gap']*z/(8*np.pi))**(1/3);q=np.linalg.norm(G,axis=1);i=(q>0)&(q<=1+D)&(F>1e-4);out[k]=np.c_[G[i],F[i]]
    print(k,i.sum()//2,'pairs, rms contrast %.3f'%np.sqrt((F[1:]**2).sum()))
np.savez_compressed(ROOT+'data/figures/bragg_directions.npz',**out)
