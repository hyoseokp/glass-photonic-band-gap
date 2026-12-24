"""Exactly solvable scalar structures: sums of finite-gap potentials of one coordinate each. One axis: spectrum = bands [j-s, j+s], j = 0..M-1, then everything above M-s. d axes added: complete gap (M-1+ds, M-ds).
Mean and mean square of the potential from the quasi-momentum: dp = prod(l-z_j) / (2 sqrt((l-e0) prod (l-a_j)(l-b_j))) dl with no net change across each gap, p = sqrt(l) - <V>/(2 sqrt l) - <V^2>/(8 l^(3/2)) - ...
python comb.py"""
import numpy as np
def axis(M,s,n=400):
    a=np.arange(M)+s;b=a+1-2*s;e0=-s;t=np.cos((np.arange(n)+.5)*np.pi/n);X=(a+b)[:,None]/2+(b-a)[:,None]/2*t;z=(a+b)/2
    for _ in range(4000):                                          # each zero is an average over its own gap with a positive weight
        W=np.zeros_like(X)
        for i in range(M):
            f=np.log(abs(X-z[i]))-.5*np.log(abs(X-a[i])*abs(X-b[i]));f[i]=0;W=W+f
        W=np.exp(W-W.max(1,keepdims=True)-.5*np.log(X-e0));y=(W*X).sum(1)/W.sum(1);d=abs(y-z).max();z=y
        if d<1e-13:break
    A=.5*(e0+(a+b).sum())-z.sum();B=.5*(.5*(e0**2+(a**2+b**2).sum())-(z**2).sum());return 2*A,8/3*(B+A*A/2)
def ratio(M,s,d):m,v=axis(M,s);E=M-.5-d*m;g=(1-2*d*s)/E;c2=d*(v-m*m)/E**2;return g/c2,c2**.5,g
if __name__=='__main__':
    m,v=axis(1,.2);print('one tooth, s .2: mean',m,'mean square',v)
    for d,Ms in ((3,(1,5,10)),(2,(10,20,40))):
        for M in Ms:
            r=max((ratio(M,s,d)+(s,)) for s in np.linspace(.02,.49/d if M<3 else .3/d,57 if M<20 else 21));c,g=r[1:3];print(f'd {d} M {M}: best gap/c^2 {r[0]:.4f} at half-width {r[3]:.4f}, c {c:.4f}, gap {100*g:.3f} %, gap/c^(4/3) {g/c**(4/3):.4f}',flush=True)
    L=np.linspace(.01,15,300001)
    for d in (2,3):f=np.pi**2/2/d*(1-2*d/np.pi*np.arcsin(np.exp(-L/2)))/L;i=f.argmax();print(f'd {d}: many teeth, gap/c^2 {f[i]:.5f} at L {L[i]:.4f}')
