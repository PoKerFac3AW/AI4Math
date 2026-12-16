"""Exact small-integer identity and floating-point diagnostics on von Mangoldt data."""
import itertools,math
import numpy as np
def exact():
    f=[0,3,-5,2,1,-7,4,2,6,-1]
    def S(n): return sum(x*y for a,x in enumerate(f) for b,y in enumerate(f) if a+b<=n)
    count=0
    for h,m in itertools.product(range(1,10),range(1,21)):
        def B(i): return sum(x for j,x in enumerate(f) if i-h<j<=i)
        assert sum(S(m+j)-S(m-1-j) for j in range(h))==sum(B(i)*B(m+h-1-i) for i in range(30))
        count+=1
    print('exact integer mirror checks',count)
def experiment(k):
    X=1<<k
    y=2*X
    f=np.zeros(y)
    prime=np.ones(y,dtype=bool)
    for p in range(2,math.isqrt(y)+1):
        if prime[p]: prime[p*p::p]=False
    prime[:2]=False
    for p in np.flatnonzero(prime):
        t=int(p)
        while t<y:
            f[t]=math.log(p)
            t*=int(p)
    f[1:]-=1
    S=np.cumsum(np.fft.irfft(np.fft.rfft(f,2*y)**2,2*y))[X:y]/X
    q=np.zeros(X)
    path=np.full(X,S.mean())
    diff=0
    prefix=np.r_[0,np.cumsum(f)]
    for j in range(k):
        h=X>>(j+1)
        av=S.reshape(-1,h).mean(1)
        d=(av[1::2]-av[::2])/2
        m=X+h
        i=np.arange(1,m+h-1)
        B=prefix[i+1]-prefix[np.maximum(0,i+1-h)]
        diff=max(diff,abs(d[0]-np.dot(B,B[::-1])/(2*h*X)))
        path+=np.repeat(np.stack([-d,d],axis=1).ravel(),h)
        q+=np.repeat(d*d,2*h)
    assert np.max(abs(path-S))<1e-10 and diff<1e-8
    assert abs(q.mean()-S.var())<1e-9
    score=abs(S-S.mean())/np.sqrt(q)
    print(k,X,'max mirror error %.2e, variance %.6f, mean Q %.6f, max score %.4f, max |S|/X %.5f'%(diff,S.var(),q.mean(),score.max(),abs(S).max()))
exact()
for k in (12,15,18): experiment(k)


def translated():
    f=[0,-2,1,5,0,2,-1,4,-7,3,3,-2,4]
    def S(n): return sum(x*y for a,x in enumerate(f) for b,y in enumerate(f) if a+b<=n)
    X=8
    for n in range(X,2*X):
        target=X*S(n)-sum(sum(S(n-r+i) for i in range(X)) for r in range(X))/X
        total=q=odd=0
        for h in (4,2,1):
            def d(m): return sum(S(m+j)-S(m-1-j) for j in range(h))/(2*h)
            z=[(d(n-k),d(n+1+k)) for k in range(h)]
            total+=sum(x-y for x,y in z)/(2*h)
            odd+=sum((x-y)**2 for x,y in z)/(4*h)
            q+=sum(x*x+y*y for x,y in z)/(2*h)
        assert total*X==target and total**2<=3*odd<=3*q
    print('translated paths and odd square checks',X)
translated()
