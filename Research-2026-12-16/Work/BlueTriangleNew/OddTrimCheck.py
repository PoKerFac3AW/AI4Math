from math import isqrt, log, sqrt
import numpy as np


def run(X):
    L = log(2*X)
    m = int(sqrt(X)*L)
    prime = np.ones(4*X+1, dtype=bool)
    prime[:2] = False
    for k in range(2,isqrt(4*X)+1):
        if prime[k]: prime[k*k::k] = False
    f = np.zeros(8*X+1)
    f[2*X+1:6*X+1] = -1
    for k in np.flatnonzero(prime):
        j = int(k)
        while j<=4*X:
            f[2*X+j] += np.log(k)
            j *= int(k)
    n = np.arange(X,2*X)
    u = f[2*X:5*X+1]
    S = np.r_[np.zeros(2*X),np.convolve(u,u).cumsum()]
    def tent(h):
        return 1-abs(np.arange(-h,h+1))/h
    def avg(h):
        return np.convolve(S,tent(h)/h,'same')[2*X+n]
    total = avg(X)
    cost = np.zeros(X)
    err = 0.
    for j in range(X.bit_length()-1):
        h = 2**j
        H = np.convolve(f,tent(h),'same')
        E = -np.diff(H)
        p = np.arange(-h,2*X+2*h)
        C = H[2*X+p]*E[2*X+n[:,None]-p]/4
        layer = C.sum(axis=1)
        err = max(err,max(abs(layer-avg(h)+avg(2*h))))
        total += layer
        cost += np.partition(abs(C),-m,axis=1)[:,-m:].sum(axis=1)
        K = isqrt(X//h)
        cells = abs(C).reshape(X,-1,h).sum(axis=2)
        Z = np.partition(cells,-K,axis=1)[:,-K:].sum(axis=1)
        U = abs(H[2*X+p]).reshape(-1,h).max(axis=1)
        V = abs(E[2*X+p]).reshape(-1,h).sum(axis=1)
        assert 16*(Z@Z)<=4*K*h*(U@U)*(V@V)+1e-7
    err = max(err,max(abs(total-S[2*X+n])))
    assert err/(X*L**2)<1e-10
    print(X, 'm',m,'absolute reconstruction error',f'{err:.4g}',
          'max trimmed cost/(XL^2)', f'{max(cost)/(X*L**2):.6g}')


for X in (32,64,128,256,512,1024): run(X)
