"""Integrals of the counting bound for a component with |G| (k0 = 1), 16 pi^2 |G| F: out above the gap, inn below. The inner integral is analytic. light=True: with the factor 1+cos^2 (and u v below the gap)."""
import numpy as np
from numpy.polynomial.legendre import leggauss
X,WT=leggauss(48)
def gl(f,pts):
    s=0.
    for a,b in zip(pts[:-1],pts[1:]):
        if b-a<1e-300: continue
        n=max(1,int(np.ceil((b-a)/2.0)))
        ed=np.linspace(a,b,n+1)
        for l,h in zip(ed[:-1],ed[1:]):
            x=.5*(h-l)*X+.5*(h+l); s+=.5*(h-l)*np.dot(WT,f(x))
    return s
def out(G,a,e,light=False):
    d=e-a; re=np.sqrt(e)
    def f(t):
        u=a+np.exp(t); s=np.sqrt(u)
        v2=(s+G)**2; v1=np.maximum((s-G)**2,e)
        L=np.log((v2-a)/(v1-a))
        # precise v1-a when v1=e
        if not light: r=L
        else:
            k=u-G*G
            r=L+((v2-v1)+(a+k)**2/a*L-k*k/a*np.log(v2/v1))/(4*u)
        return np.where(v2>v1,r,0.)
    # breakpoints: s-G=re, G-s=re, s=G
    P=[np.log(d)]
    for q in (re+G,G-re,G):
        if q>re: P.append(np.log(q*q-a))
    # near-singular point of the inner log: none (v1>=e)
    P=sorted(P); T=max(P[-1],0.)+90.
    # graded towards the kinks
    B=[]
    for p,q in zip(P,P[1:]+[T]):
        B.append(p); w=q-p
        for z in (1e-6,1e-4,1e-3,1e-2,.05,.2,.5):
            B.append(p+z*w)
        for z in (.2,.05,1e-2,1e-3,1e-4,1e-6): B.append(q-z*w)
    B.append(T); B=sorted(set(B))
    return gl(f,B)
def inn(G,b,f0,light=False):
    d=b-f0; rf=np.sqrt(f0)
    if G>=2*rf: return 0.
    def f(t):
        u=b-np.exp(t); s=np.sqrt(np.maximum(u,0.))
        v2=np.minimum((s+G)**2,f0); v1=(s-G)**2
        ok=v2>v1; v2=np.where(ok,v2,v1)
        w1=b-v1; w2=b-v2      # w1>w2
        L=np.log(w1/w2)
        if not light: r=L
        else:
            k=u-G*G
            r=(u*b+(b+k)**2/4)*L-(u+(b+k)/2)*(w1-w2)+(w1*w1-w2*w2)/8
        return np.where(ok,r,0.)
    P=[np.log(d),np.log(b)]
    for q in (rf-G,G-rf,G):
        if 0<q<rf: P.append(np.log(b-q*q))
    P=sorted(P); B=[]
    for p,q in zip(P[:-1],P[1:]):
        w=q-p
        for z in (0,1e-6,1e-4,1e-3,1e-2,.05,.2,.5): B.append(p+z*w)
        for z in (.2,.05,1e-2,1e-3,1e-4,1e-6): B.append(q-z*w)
    B.append(P[-1]); B=sorted(set(B))
    return gl(f,B)
