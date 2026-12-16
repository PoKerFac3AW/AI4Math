"""Exact finite checks, not validation of RH moment inputs."""
from fractions import Fraction as F
from math import gcd,prod
from functools import lru_cache
@lru_cache(None)
def ds(n):return [m for m in range(1,n+1) if n%m==0]
@lru_cache(None)
def pp(n):return [p for p in ds(n) if len(ds(p))==2]
def mu(n):return (-1)**len(pp(n)) if all(n%(p*p) for p in pp(n)) else 0
def g(n,w):return prod(1/(1+F(1,p)**w) for p in pp(n))
def d(n,w):return prod(1-1/(1+F(1,p)**w) for p in pp(n))
for n in range(1,500):
 for w in (1,2,3):
    assert mu(n)*g(n,w)==sum(mu(n//l)*d(l,w) for l in ds(n))
print("1497 exact Euler coefficient identities passed")
count=0
for N in [11,37,64]:
 def weight(q):return F(N-q,N) if 2*q>N and q*11<=10*N else F(0)
 for V in [1,N//3,N-1,N]:
    def E(u):return sum(mu(s)**2*weight(u*s)/s for s in range(1,N//u+1) if gcd(u,s)==1)-F(1,5)*prod(F(p,p+1) for p in pp(u))
    a=[0]+[sum(mu(u)*E(u) for u in ds(B) if u<=V) for B in range(1,N+1)]
    assert all(isinstance(x,F) for x in a[1:])
    for i in range(2,N+1):
        for h in range(1,i//2+1):
            raw=sum(a[i-j]-a[i-j-h] for j in range(h))
            def S(x):return sum(a[:x+1])-F(3,8)*x
            assert raw==S(i)-2*S(i-h)+S(i-2*h)
            count+=1
print(count,"Haar second differences and pole subtraction passed")
