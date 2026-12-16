from math import isqrt
import numpy as np


def run(X):
    base = 4*X
    grid = np.arange(-base, base+1)
    f = np.zeros(len(grid))
    f[grid>0] = -1
    prime = np.ones(base+1,dtype=bool)
    prime[:2] = False
    for k in range(2,isqrt(base)+1):
        if prime[k]: prime[k*k::k] = False
    for k in np.flatnonzero(prime):
        j = int(k)
        while j<=base:
            f[base+j] += np.log(k)
            j *= int(k)
    F = f.cumsum()
    p = np.arange(X//4,2*X+1)
    n = np.arange(X,2*X)
    q = n[:,None]-p
    M = np.zeros(X)
    MP = np.zeros_like(q,dtype=float)
    maxerr = 0.
    def tent(h):
        return np.maximum(0.,1-np.abs(np.arange(-h,h+1))/h)
    def conv(v,w):
        return np.convolve(v,w,'same')
    def avg(r):
        return np.mean(F[base+p[:,None]+np.arange(-r,r)],axis=1)
    def back(v,h):
        return conv(v,np.r_[np.zeros(h-1),np.ones(h)])
    def diff(h):
        return F-np.roll(F,h)
    def star(v,left,right,r):
        a = left//r*r
        b = (right//r+1)*r
        y = v[base+a:base+b]
        sq = np.sum(np.max(abs(y.reshape(-1,r)),axis=1)**2)
        assert sq<=y@y/r+2*np.linalg.norm(y)*np.linalg.norm(np.diff(y))+1e-7
        return sq
    for j in range(X.bit_length()-4):
        r = 2**j
        H = conv(f,tent(r))
        b = (np.roll(H,r)-np.roll(H,-r))/4
        maxerr = max(maxerr,max(abs(b[base+p]-(avg(r)-avg(2*r)))))
        V = abs(H)
        for k in range(X.bit_length()-1):
            h = 2**k
            V += abs(conv(H,tent(h)/h)-conv(H,tent(2*h)/(2*h)))
            e = back(diff(r),h)-back(diff(h),r)
            maxerr = max(maxerr,max(abs(e[base-X:base+2*X])))
        mat = abs(b[base+p])*V[base+q]
        m = mat.max(axis=1)
        U2 = star(b,p.min(),p.max(),r)
        V2 = star(V,q.min(),q.max(),r)
        assert m@m<=2*r*U2*V2+1e-7
        assert max(mat.sum(axis=1))<=2*r*np.sqrt(U2*V2)+1e-7
        M += m
        MP += mat
    assert maxerr<1e-8 and np.all(M>=MP.max(axis=1)-1e-7)
    print('X',X,'pairs',q.size,'identity error',f'{maxerr:.3g}',
          'RMS(M)/X',f'{np.sqrt(np.mean(M**2))/X:.5g}',
          'max(M)/X',f'{max(M)/X:.5g}')


if __name__ == '__main__':
    for X in (64,128,256,512,1024): run(X)
