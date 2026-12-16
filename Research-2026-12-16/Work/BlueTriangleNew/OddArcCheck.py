"""Finite exact-grid Fourier tests of sharp antisymmetric tents. NumPy only."""
import numpy as np
from math import isqrt
def run(X):
    N=16*X
    p=np.ones(3*X+1,dtype=bool)
    p[:2]=False
    for i in range(2,isqrt(3*X)+1):
        if p[i]:p[i*i::i]=False
    f=np.zeros(N)
    f[1:3*X+1]=-1
    for q in np.flatnonzero(p):
        t=int(q)
        while t<=3*X:
            f[t]+=np.log(q)
            t*=int(q)
    a=np.fft.fftfreq(N)
    P=np.fft.fft(f)
    R=int(X**.2)
    maj=np.zeros(N,dtype=bool)
    for q in range(2,R+1):
        m=np.rint(abs(a)*q)
        maj|=(m>=1)&(np.gcd(m.astype(int),q)==1)&(abs(abs(a)*q-m)<=2*R/X)
    pref=np.r_[0.,np.cumsum(f)]
    worst=0.
    print('X',X,'R',R,'grid',N)
    for h in [1,4,16,64,256]:
        K=np.sinc(h*a)**2*h/np.sinc(a)**2
        r=np.fft.ifft(P**2*K/(2*X)).real
        ma=np.fft.ifft(P**2*K*maj/(2*X)).real
        mi=np.fft.ifft(P**2*K*(~maj)/(2*X)).real
        k=h//2
        n=np.arange(X,2*X)
        def odd(v):return v[n-k]-v[n+1+k]
        W,M,U=map(odd,(r,ma,mi))
        assert np.max(np.abs(W-M-U))<1e-8
        lhs=np.max(np.abs(M))
        bound=np.sum(np.abs(P)**2*K*maj*np.abs(np.sin(np.pi*(2*k+1)*a)))/(X*N)
        assert lhs<=bound+1e-8
        v=mi-np.roll(mi,-(2*k+1))
        rhs=np.mean(abs(P)**4*K**2*(~maj)*np.sin(np.pi*(2*k+1)*a)**2)/X**2
        assert abs(v@v-rhs)<1e-8*(1+rhs)
        for idx in (0,X//3,X-1):
            def d(m):
                i=np.arange(1,m+h-1)
                B=pref[i+1]-pref[np.maximum(0,i+1-h)]
                return B@B[::-1]/(2*h*X)
            x=n[idx]
            worst=max(worst,abs(W[idx]-d(x-k)+d(x+1+k)))
        print(h,'max abs W, major, minor, major envelope',*(round(y,7) for y in [max(abs(W)),lhs,max(abs(U)),bound]))
    print('worst reconstruction',worst)
    assert worst<1e-8
for X in (4096,16384):run(X)
