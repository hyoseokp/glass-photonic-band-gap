# largest width allowed by the short forms of the bound against the rms contrast, for <k0/|G|> = .55 (the value of the light crystals): scalar g <= (q/2x) ln^2(8/((1-x)g)); light g <= (1/x){c^2(1+g/2) + (Q/2) ln^2(3.2/((1-x)g))}; valid for g <= .3, (1-x)g <= .12
import os
import numpy as np
G=np.geomspace(1e-7,.3,40000);X=np.linspace(.3,.97,68);out=[]
def top(rhs):
    ok=np.ones(len(G),bool)
    for x in X:y=(1-x)*G;ok&=(G<=rhs(G,x))|(y>.12)
    return G[ok].max()
f=lambda g:2*(np.sqrt(1+g/2)-np.sqrt(1-g/2))/(np.sqrt(1+g/2)+np.sqrt(1-g/2))
for c in np.geomspace(.005,.3,61):
    q=.55*c*c;s=top(lambda g,x:q/2/x*np.log(8/((1-x)*g))**2);l=top(lambda g,x:(c*c*(1+g/2)+q/2*np.log(3.2/((1-x)*g))**2)/x);out.append((c,q,f(s) if s<.299 else np.nan,f(l) if l<.299 else np.nan,q*np.log(1/q)**2/2 if q<=.02 else np.nan))
o=np.array(out);np.savetxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../data/figures/bound_curve.txt'),o,header='rms contrast, q, scalar bound (frequency), light bound (frequency), q ln^2(1/q)/2');print(o[::6].round(6))
