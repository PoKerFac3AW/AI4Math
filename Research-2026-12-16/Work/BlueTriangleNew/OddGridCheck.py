from math import isqrt, log
import numpy as np


def run(X):
    L = log(2*X)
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
    def avg(v,h):
        return np.convolve(v,(1-abs(np.arange(-h,h+1))/h)/h,'same')
    def root(h):
        return avg(avg(avg(S,h),h),h)[2*X+n]
    total = root(X//8)
    err = 0.
    samples = 0
    cost = np.zeros(X)
    for j in range(X.bit_length()-4):
        h = 2**j
        H = avg(f,h)*h
        E = -np.diff(H)
        p = np.arange(-4*h,2*X+4*h)
        layer = np.zeros(X)
        d = int((h*L)**(2/3)) if h>L**2 else max(1,int(h/L**.5))
        for a,b in [(h,h),(h,2*h),(2*h,2*h)]:
            A = avg(H,a)[2*X+p]
            B = avg(E,b)
            for start in range(0,X,64):
                idx = slice(start,start+64)
                C = A*B[2*X+n[idx,None]-p]/4
                layer[idx] += C.sum(axis=1)
                assert not C[:,[0,-1]].any()
                pad = (-len(p))%d
                grid = np.pad(C,((0,0),(0,pad))).reshape(len(C),-1,d).sum(axis=1)*d
                delta = abs(grid-C.sum(axis=1)[:,None]).max(axis=1)
                bound = d*d*abs(np.diff(C,n=2,axis=1)).sum(axis=1)/8
                assert np.all(delta<=bound+1e-8)
                samples += grid.size
                k = int(h/L)
                if k:
                    cells = abs(C).reshape(len(C),-1,h)
                    cost[idx] += np.partition(cells,-k,axis=2)[:,:,-k:].sum(axis=(1,2))
        err = max(err,max(abs(layer-root(h)+root(2*h))))
        total += layer
    err = max(err,max(abs(total-S[2*X+n])))
    assert err < 1e-7
    print(X,'phase tests',samples,'max error',f'{err:.4g}','max trim/(X L^2)',f'{max(cost)/(X*L**2):.5g}')


for X in (64,128,256,512,1024,2048): run(X)
