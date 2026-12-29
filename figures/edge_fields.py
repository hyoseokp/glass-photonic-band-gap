"""|E|^2 of the modes at the two band edges of silica_1.444 in the plane z=0, for Fig. 3 (figures/fig_design.py); plane waves, CPU"""
import os,sys,json,numpy as np,time;R=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';sys.path.insert(0,R)
from independent.planewaves import Crystal
t=time.time();c=Crystal(R+'crystals/silica_1.444.json',M=128,mm=40);d=json.load(open(R+'crystals/silica_1.444.json'))
from crystal import level
n=160;x=np.arange(n)/n;X,Y=np.meshgrid(x,x,indexing='ij');P=np.stack([X,Y,0*X],-1).reshape(-1,3);S=level(d,n)[:,:,0]>0;eps=np.where(S,d['index']**2,1.).ravel();out={'solid':S}
for k,N in zip(d['limiting_bloch_vectors'],(208,209)):    # band 208 is highest at Gamma, band 209 lowest near H
    e,v,m=c.bands(2*np.pi*np.array(k),900,lo=N-1,hi=N+1,vectors=True);print(np.round(k,3),N,np.round(e/c.kn2,5),round(time.time()-t),'s',flush=True)
    q=2*np.pi*np.array(k)+m@c.G;qn=np.linalg.norm(q,axis=1);qh=np.where(qn[:,None]>1e-9,q/np.maximum(qn,1e-9)[:,None],[[0,0,1.]]);a=np.where(np.abs(qh[:,[2]])<.9,[[0,0,1.]],[[1.,0,0]]);u=np.cross(a,qh);u/=np.linalg.norm(u,axis=1)[:,None];w=np.cross(qh,u);y=v[:,1]
    D=(qn*y[:len(m)])[:,None]*u+(qn*y[len(m):])[:,None]*w    # D of the mode, the basis of planewaves.ham; |D|^2/eps averages to the energy
    F=np.exp(1j*(P@q.T))@D;I=(np.abs(F)**2).sum(1)/eps**2/(e[1]);out[str(N)]=I.reshape(n,n);print('mean eps|E|^2 in the plane %.3f'%(I*eps).mean())
np.savez_compressed(R+'data/figures/edge_fields_silica_1.444.npz',**out)
