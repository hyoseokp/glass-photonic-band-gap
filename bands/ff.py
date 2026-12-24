"""Plane waves with the correct factorisation at the interface (normal-vector rule): E_n = [1/eps] D_n, E_t = [eps]^-1 D_t, normals from the level function.
Same matrix size as ho.py, but the error falls much faster with the cut-off. Use FF in place of Crystal; eh() then returns the Fourier transform of the fill and of the six products of normals."""
from ho import *
class FF(Crystal):
    def normal(s,z):
        """P = f v v^T, v = grad g; returns f and f' = df / d v^2"""
        g2=(z**2).sum(0);d=float(os.environ.get('FFD','.05'))*g2.mean();e=torch.exp(-(g2/d)**2);q=g2.clamp_min(1e-12);f=(1-e)/q;return f,(2*g2/d**2*e-f)/q
    def grad_g(s,y):
        v=torch.as_tensor(y,device=s.dev,dtype=torch.float64)[1:];v=v/v.norm();a=(v[:s.P].to(torch.complex128) if s.real else torch.complex(v[:s.P],-v[s.P:]))/2**.5;q=torch.as_tensor(s.G@s.b,device=s.dev)*2j*np.pi;f=torch.stack([a*q[:,i] for i in range(3)]);z=torch.zeros(3,s.M**3,dtype=torch.complex128,device=s.dev).index_add(1,s.ip,f).index_add(1,s.im,f.conj());return torch.fft.ifftn(z.view(3,s.M,s.M,s.M),dim=(1,2,3),norm='forward').real
    def eh(s,y,R):
        with torch.no_grad():
            p,g=s.level(torch.as_tensor(y,device=s.dev,dtype=torch.float64));th=.5*(1+torch.erf(p/g/(2**.5*s.w)));z=s.grad_g(y);c,_=s.normal(z)
            o=[torch.fft.fftn(th,norm='forward').reshape(-1)*s.D]+[torch.fft.fftn(c*z[i]*z[j],norm='forward').reshape(-1)*(s.D>0) for i in range(3) for j in range(i,3)];o=torch.stack(o)
        o=(o.real if s.real else o).to(s.c);o.R=R;return o
    def solve(s,th,ks,E0,nb,vec=True,dk=False,full=False,fields=False):
        R=th.R;g,q=s.waves(ks);h,U=s.basis(q);nk,N=len(ks),s.Nw;ix=(((g[:,:,None]-g[:,None])%s.M)*s.S).sum(-1);I=torch.eye(N,dtype=s.c,device=s.dev);T=th[0][ix];A=torch.cholesky_inverse(torch.linalg.cholesky(I+(R-1)*T));X=I+(1/R-1)*T-A;del T;P=s.p;p=P*(s.pb-s.pa);j=torch.arange(s.nn-nb,s.nn+nb,device=s.dev)
        ex=lambda a:a.repeat_interleave(P,1).repeat_interleave(P,2) if P>1 else a;H=(U.mT@U)*ex(A);n=1;Q={}
        for a in range(3):
            for b in range(a,3):
                Y=X@th[n][ix];n+=1;Y=(Y+Y.mH)/2;u,v=U[:,a],U[:,b];K=u[:,:,None]*v[:,None]*ex(Y);H=H+K+(K.mH if b>a else 0)
                if vec:Q[a,b]=Y
        del X
        if full or P*N<720:w,v=torch.linalg.eigh((H+H.mH)/2);w=w[:,s.nn-nb:s.nn+nb];v=v[:,:,s.nn-nb:s.nn+nb]
        else:
            V=H[:,p:,:p];F=torch.eye(P*N-p,dtype=H.dtype,device=s.dev)*E0-H[:,p:,p:];S=torch.linalg.solve(F,V) if s.dev!='cpu' else torch.stack([torch.linalg.solve(a_,b_) for a_,b_ in zip(F,V)]);del F;K=H[:,:p,:p]+V.mH@S;w,v=torch.linalg.eigh((K+K.mH)/2);j=j-P*s.pa;w,v=w[:,j],v[:,:,j];o=S@v;nr=1+(o.abs()**2).sum(1);w=E0+(w-E0)/nr;v=torch.cat([v,o],1)/nr[:,None]**.5;del S,V,K
        if not vec:return w
        c=(U[:,None]*v.mT[:,:,None]).view(nk,2*nb,3,N,P).sum(-1);d=torch.einsum('kij,kbcj->kbci',A,c)
        for (a,b),Y in Q.items():
            d[:,:,a]+=torch.einsum('kij,kbj->kbi',Y,c[:,:,b])
            if b>a:d[:,:,b]+=torch.einsum('kij,kbj->kbi',Y,c[:,:,a])
        if fields and P==2:                                                                  # velocity matrices of the bands kept: <i| dH / dk |j>, k cartesian
            hh=(h[:,None]*v.mT[:,:,None]).view(nk,2*nb,3,N,P).sum(-1);vm=[]
            for a in range(3):X=hh[:,:,(a+1)%3].conj()@d[:,:,(a+2)%3].mT-hh[:,:,(a+2)%3].conj()@d[:,:,(a+1)%3].mT;vm.append(X+X.mH)
            s.vm=torch.stack(vm,1).to(torch.complex128);del hh,X
        if fields:                                                                           # A c, A (1 - P) c, c, P c with P = n n^T, and ([1/eps] - A) c: what the exact derivative of the matrix needs
            a_=torch.einsum('kij,kbcj->kbci',A,c);p_=torch.zeros_like(c);n=1
            for a in range(3):
                for b in range(a,3):
                    Z=th[n][ix];n+=1;p_[:,:,a]+=torch.einsum('kij,kbj->kbi',Z,c[:,:,b])
                    if b>a:p_[:,:,b]+=torch.einsum('kij,kbj->kbi',Z,c[:,:,a])
            return w,torch.cat([a_,a_-torch.einsum('kij,kbcj->kbci',A,p_),c,p_,c+(1/R-1)*torch.einsum('kij,kbcj->kbci',th[0][ix],c)-a_],2),g
        r=[w,d,g]
        if dk and P==1:r.append(2*((h[:,None]*v.mT[:,nb-1:nb+1,None]).conj()*d[:,nb-1:nb+1,:1]).sum(-1).real)
        elif dk:hh=(h[:,None]*v.mT[:,nb-1:nb+1,None]).view(nk,2,3,N,2).sum(-1);z=d[:,nb-1:nb+1];r.append(2*torch.stack([(z[:,:,(a+1)%3]*hh[:,:,(a+2)%3].conj()*-1+z[:,:,(a+2)%3]*hh[:,:,(a+1)%3].conj()).sum(-1).real for a in range(3)],-1))
        return r
