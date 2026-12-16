from math import gcd, log, pi, sqrt
import numpy as np


def run(N):
    a = np.arange(1,N+1)
    mu = np.ones(2*N+1)
    lam = np.zeros(N)
    for p in range(2,2*N+1):
        if any(p%d==0 for d in range(2,int(sqrt(p))+1)):
            continue
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
        j = p
        while j<=N:
            lam[j-1] = log(p)
            j *= p
    coeff = np.r_[0.,mu[1:N+1]*np.log(N/a)/a]
    b = np.array([0.]+[sum(coeff[q::q]) for q in a])
    R = [np.array([k/q for k in range(1,q) if gcd(k,q)==1]) for q in a]
    waves = [np.exp(2j*pi*x[:,None]*a) for x in R]
    C = np.array([w.sum(axis=0).real for w in waves])
    U = b[2:]@C[1:]
    f = U+b[1]-1-log(N)*(a==1)
    assert max(abs(f-(lam-1)))<1e-9
    extra = np.arange(N+1,2*N+1)
    c = (1-b[1])/sum(1/extra)
    beta = np.pad(b,(0,N))
    V = np.zeros(N)
    for q in range(1,2*N+1):
        beta[q] += c*sum(1/extra[extra%q==0])
        if q>1:
            for d in range(1,q+1):
                if q%d==0:
                    V[d-1::d] += beta[q]*d*mu[q//d]
    assert abs(beta[1]-1)<1e-10 and max(abs(V-f-log(N)*(a==1)))<1e-8
    def tri(v,w):
        return v[:-1]@w[:-1].cumsum()[::-1]
    Q = int(sqrt(N*log(2*N)))
    assert abs(tri(V,V)-2*log(N)*sum(f[:-1])-log(N)**2-tri(f,f))<1e-7
    diag = np.array([sum((a-1)*c) for c in C])
    box = b[2:Q+1]@C[1:Q]
    off = 0j
    err = 0.
    for q in range(2,Q+1):
        for r in range(2,Q+1):
            x,y = R[q-1][:,None],R[r-1][None,:]
            mask = x!=y
            z,w = np.broadcast_arrays(np.exp(2j*pi*x),np.exp(2j*pi*y))
            z,w = z[mask],w[mask]
            D = lambda t: t/(1-t)
            K = D(z)*D(w)-D(w)*w**N*D(z/w)-D(z)*z**N*D(w/z)
            direct = waves[q-1][:,:-1]@waves[r-1][:,:-1].cumsum(axis=1)[:,::-1].T
            err = max(err,np.max(abs(direct[mask]-K),initial=0.))
            off += b[q]*b[r]*sum(K)
    assert abs(off+sum(b[2:Q+1]**2*diag[1:Q])-tri(box,box))<1e-7
    assert err<1e-6
    print('N',N,'Q',Q,'max kernel error',f'{err:.3g}','box off',f'{off.real:.5g}',
          'full diagonal',f'{sum(b[2:]**2*diag[1:]):.5g}','S',f'{tri(f,f):.5g}')


for N in (12,25,50,96,150): run(N)
