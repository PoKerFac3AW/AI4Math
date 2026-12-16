"""Finite Haar, Mobius separation and Euler-weight checks; no asymptotic proof."""
from fractions import Fraction as F
from math import gcd,prod
from functools import lru_cache
@lru_cache(None)
def ds(n):return [d for d in range(1,n+1) if n%d==0]
def pp(n):return [p for p in ds(n) if len(ds(p))==2]
def mu(n):return (-1)**len(pp(n)) if all(n%(p*p) for p in pp(n)) else 0
def rho(n):return prod(F(p,p+1) for p in pp(n))
def f(n,R,j):return mu(n)*(gcd(n,R)==1)*rho(n)**j
def g(n,R,j):return prod(1 if R%p==0 else 1-rho(p)**j for p in pp(n))
for R in [1,2,6,35,105]:
 for n in range(1,121):
    for j in range(3):
        assert f(n,R,j)==sum(mu(d)*g(n//d,R,j) for d in ds(n))
print(1800,"exact Euler-convolution checks")
def side(x,b,k,R,j):
    return f(x//(b*k),R*k,j) if x%(b*k)==0 else 0
count=0
for M in [44,57,92]:
 for b,c in [(1,1),(2,3),(3,1)]:
  for h in [1,2,4]:
   for R,j in [(1,0),(2,1),(5,2)]:
    y=2*h
    def signs(d):return 1 if d<h else -1
    direct=0
    for i in range(y+1,M-y):
     for d in range(2*h):
      for z in range(2*h):
       B=i-d;C=M-i-z
       if B%b or C%c or gcd(B//b,C//c)>1:continue
       direct+=signs(d)*signs(z)*f(B//b,R,j)*f(C//c,R,j)
    sep=0
    for k in range(1,M//max(b,c)+1):
        if not f(k,R,j):continue
        def U(x,l):return sum(signs(d)*side(x-d,l,k,R,j) for d in range(2*h))
        sep+=mu(k)*f(k,R,j)**2*sum(U(i,b)*U(M-i,c) for i in range(y+1,M-y))
    assert sep==direct
    count+=1
print(count,"exact reflected Haar separation checks")

