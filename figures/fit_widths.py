"""fits of the widths in Figs. 1(e) and 3(a): w = A (n - n0), least squares of ln w. The exponent 1 is that of Eq. (2). 208 bands at 1.40 and 1.4142: crystals/more_coefficients/index_*_23726_pairs.json, 104,000 plane waves"""
import numpy as np
from scipy.optimize import least_squares
W={136:[(1.45,.168),(1.48,.442),(1.52,.836),(1.6,1.499),(1.7,2.212)],208:[(1.3835,.0068),(1.4,.0673),(1.4142,.1475),(1.444,.375)],416:[(1.33884,.0055),(1.34098,.0131),(1.444,.523)],832:[(1.323,0.0064),(1.444,.524)]}
N=list(W)
def fit(p0=None):
    def f(v):
        o=[]
        for i,n in enumerate(N):
            x,w=np.array(W[n]).T;n0=x[0]-np.exp(v[2*i+1]);o+=list(v[2*i]+(v[-1] if p0 is None else p0)*np.log(x-n0)-np.log(w))
        return np.array(o)
    r=least_squares(f,[1.5,-5]*4+[1.2]);v=r.x;p=v[-1] if p0 is None else p0
    return {n:(np.exp(v[2*i]),W[n][0][0]-np.exp(v[2*i+1]),p) for i,n in enumerate(N)},np.exp(np.sqrt((r.fun**2).mean()))
P,_=fit(1.)
if __name__=='__main__':
    for p in (1.,):
        q,e=fit(p);print('p',p,'typical factor %.2f'%e)
        for n in N:A,n0,k=q[n];x,w=np.array(W[n]).T;print(' ',n,'A %.2f n0 %.4f p %.2f'%(A,n0,k),np.round(A*(x-n0)**k/w,2))
