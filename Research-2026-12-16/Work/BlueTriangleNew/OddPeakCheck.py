import numpy as np
from math import isqrt


def box(v, h):
    s = np.r_[0., v.cumsum()]
    i = np.arange(len(v)) + 1
    return s[i] - s[np.maximum(i-h, 0)]


def smooth(v, h):
    return box(box(v, h)[::-1], h)[::-1]/h**2


def check(X):
    L = np.log(2*X)
    J = X.bit_length()-1
    hs = [2**k for k in range(J)]
    N = 8*X
    a = np.arange(N)
    inside = (a >= 1) & (a <= 3*X)
    B = np.sqrt(X)*L
    p = 3*X//4
    # Fixed rescaling keeps several nonempty levels in the small samples.
    amp = B/32
    rs = [r for r in hs if 8*amp <= r <= X//8]
    assert len(rs)>=2
    def chain(c, coeff):
        F = np.zeros(N)
        for r,b in coeff:
            t = np.arange(-r,r+1)
            F[c+t] += b*(1-np.abs(t)/r)
        return np.diff(F, prepend=0.)
    def conv(u,v):
        return np.fft.irfft(np.fft.rfft(u)*np.fft.rfft(v), n=N)
    def cost(u,v):
        w = conv(u,v)
        S = w.cumsum()
        total = np.zeros(X)
        err = 0.
        sl = slice(X,2*X)
        for h in hs:
            g = (smooth(S,h)-smooth(S,2*h))[sl]
            d = smooth(w,h)*h/2
            direct = (box(d,h)[sl]-box(d,h)[X+h:2*X+h])/(2*h)
            err = max(err, np.max(np.abs(g-direct))/(X*L**2))
            total += abs(g)
        assert err < 1e-8, err
        return np.max(abs(S[sl]))/B**2, max(total)/B**2, err
    u = chain(p,[(r,amp) for r in rs])
    odd = np.zeros(N)
    for r in rs:
        t = np.arange(1,r)
        bump = amp*2*np.minimum(t,r-t)/r
        odd[p+t] += bump
        odd[p-t] -= bump
    z = np.diff(odd,prepend=0.)
    mixed = conv(u,z).cumsum()[2*p]/amp**2
    assert mixed >= len(rs)-1e-7
    assert max(abs(u+z)) <= 1
    print(X,'levels',len(rs),'mixed/amp^2',round(mixed,6))
    assert max(abs(u)) <= .500001
    M = np.cumsum((1+u)*inside)
    v = L*np.diff(np.floor(M/L),prepend=0.)-inside.astype(float)
    assert np.max(abs(np.cumsum(v-u))) < L+1e-6
    prime = np.ones(3*X+1, dtype=bool)
    prime[:2] = False
    for k in range(2,isqrt(3*X)+1):
        if prime[k]: prime[k*k::k] = False
    f = -inside.astype(float)
    for k in np.flatnonzero(prime):
        j = int(k)
        while j <= 3*X:
            f[j] += np.log(k)
            j *= int(k)
    F = f.cumsum()
    def pick(lo,hi):
        c = lo+np.argmax(abs(F[lo:hi]))
        avg = lambda r: F[c-r:c+r].mean()
        scales = [r for r in hs if np.sqrt(X)<=r<=X//16]
        U = chain(c,[(r,avg(r)-avg(2*r)) for r in scales])
        assert abs(U.cumsum()[c]-avg(scales[0])+avg(2*scales[-1])) < 1e-7
        return U
    U,V = pick(X//2,3*X//4),pick(3*X//4,X)
    rebuilt = sum(conv(x,y) for x in (U,f-U) for y in (V,f-V))
    assert max(abs((rebuilt-conv(f,f)).cumsum()))/B**2 < 1e-8
    for name,x,y in [('smooth',u,u),('rounded',v,v),('Lambda chains',U,V)]:
        print(X, name, 'max S/B^2, max sum X|g|/B^2, identity error:',
              *(f'{z:.6g}' for z in cost(x,y)))


if __name__ == '__main__':
    for X in (4096,16384,65536): check(X)
