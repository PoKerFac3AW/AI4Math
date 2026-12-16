"""Exact rational checks, not a zeta theorem."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache
@lru_cache(None)
def mu(n):
    r=1
    p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0:return 0
            r=-r
        p+=1
    return -r if n>1 else r
def a(n):return mu(n) if gcd(n,6)==1 else 0
@lru_cache(None)
def W(H):
    w=[F(0)]*(6*H)
    h=1
    while h<=H:
        for d in range(2*h):
            for e in range(2*h):
                sign=1 if (d<h)==(e<h) else -1
                for l,b in enumerate((11,8,2)):
                    w[l*h+d+e]+=F(b*sign,12*h)
        h*=2
    return w
for H in [1,2,4,8,16,32,64,128]:
    w=W(H)
    assert sum(w)==sum(s*t for s,t in enumerate(w))==0
    assert sum(s*s*t for s,t in enumerate(w))==F(8*H**3-1,2)
    assert all(w[s]==1-F(11*(s+1),12*H) for s in range(2,2*H))
    y=[(m,a(m)) for m in range(83,105)]
    assert sum(v*z*sum((4*m+4*n+s)**2*t for s,t in enumerate(w)) for m,v in y for n,z in y)==F(8*H**3-1,2)*sum(v for _,v in y)**2
print('8 dyadic kernels, moments and signed square identities passed')
count=0
for x in range(2000,2090):
 for R in [2,4]:
    N0,N1=2*x+4*R,2*x+8*R
    for H0,H1 in [(64,64),(64,128),(128,64)]:
        vals=range((x+3)//4,(x+R)//4+1)
        K=H0-H1+F(11*(N1-N0),12)
        assert abs(K)>=3*R
        assert sum(a(m)*a(n)*(H0*W(H0)[N0-4*m-4*n]-H1*W(H1)[N1-4*m-4*n]) for m in vals for n in vals)==K*sum(a(m) for m in vals)**2
        count+=1
print(count,'two-center squares including unequal dyadic endpoints passed')
count=0
for N in range(5000,5080):
 for m in range((48*N+399)//400,52*N//400+1):
    for s in range(1,7):
        val=F(mu(2*m*s)*mu(s),s) if N<4*m*s and 40*m*s<=17*N else F(0)
        assert val==(-F(a(m),3) if s==3 else 0)
        count+=1
for n in range(1,10001):
    assert mu(n)==sum(mu(d)*a(n//d) for d in [1,2,3,6] if n%d==0)
print(count,'top coefficient tests and 10000 inverse identities passed')
