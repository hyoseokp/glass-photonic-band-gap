# exact scalar crystals: sum of three one-dimensional finite-gap potentials with M equal bands [j-s,j+s]; axis() of comb.py, tested here on the Lame potential
import os,numpy as np
from scipy.special import ellipj,ellipk
from comb import axis
for s in (.05,.1,.2,.3):                                               # one gap: V = 2 m sn^2(x|m), band [m,1], then everything above 1+m; scaled to [-s,s], above 1-s
    m=1-2*s;m=(1-2*s);x=np.linspace(0,2*ellipk(m),20001)[:-1];V=2*m*ellipj(x,m)[0]**2;u=2*s/(1-m);V=(V-m)*u-s;a,b=axis(1,s);print('test s %.2f: mean %.6f %.6f  mean square %.6f %.6f'%(s,V.mean(),a,(V**2).mean(),b))
R=[]
for M in (1,2,3,4,5,6,8,10,14,20,28,40):
    for s in np.linspace(.004,.49/3 if M<3 else .3/3*1.45,40):
        m,v=axis(M,s);E=M-.5-3*m;w=1-6*s
        if w<=0:continue
        lo,hi=M-1+3*s-3*m,M-3*s-3*m;c=(3*(v-m*m))**.5/E
        if lo<=0:continue
        R.append((M,s,c,w/E,2*(hi**.5-lo**.5)/(hi**.5+lo**.5)))
R=np.array(R);np.savetxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../data/figures/exact_structures.txt'),R,header='bands per axis, half-width s, rms contrast c, gap in energy, gap in frequency')
for M in np.unique(R[:,0]):r=R[R[:,0]==M];i=(r[:,3]/r[:,2]**2).argmax();print('M %d: largest gap/c^2 (energy) %.4f at c %.4f, gap %.4f energy %.4f frequency'%(M,r[i,3]/r[i,2]**2,*r[i,2:]))
