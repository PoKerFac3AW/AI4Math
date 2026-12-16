"""Finite verification for the actual coprime top box. Analytic bounds are paper only."""
from math import gcd,log
from fractions import Fraction as F
from cmath import exp,pi
from functools import lru_cache
@lru_cache(None)
def mu(n):
    v=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:return 0
            v=-v
    return v
@lru_cache(None)
def ds(n):return [i for i in range(1,n+1) if n%i==0]
@lru_cache(None)
def phi(n):return sum(gcd(i,n)==1 for i in range(n))
def c(r,n):return sum(a*mu(r//a) for a in ds(r) if n%a==0)
def ca(r,n):return sum(exp(2j*pi*i*(n%r)/r) for i in range(r) if gcd(i,r)==1)
z=0
for q in range(2,24):
 for r in range(2,24):
    if gcd(q,r)>1:continue
    for n in range(1,31):
        assert abs(sum(mu(s)*q//s*ca(r,n*s*pow(q,-1,r)) for s in ds(q))-phi(q)*c(r,n))<1e-8
        z+=1
print(z,"inverse-to-Ramanujan and divisor expansions passed")
cases=0
for N in [28,51,72]:
 for h in [1,N//12]:
  for M in [N,N-h,N-2*h]:
   i=M//2
   weights={}
   for d in range(2*h):
    for j in range(2*h):
        n=M-d-j
        weights[n]=weights.get(n,F(0))+F((1 if d<h else -1)*(1 if j<h else -1)*(N*N+(d-i)**2),N*N*h)
   assert sum(weights.values())==0
   for D in [h,2*h,N]:
    direct=0
    alt=0
    for r in range(N//2+1,N):
     for q in range(N//2+1,N):
      if gcd(q,r)==1:
        direct+=mu(q)*phi(q)/q*log(N/q)*mu(r)*log(N/r)/r*sum(float(f)*sum(a*mu(r//a) for a in ds(r) if a<=D and n%a==0) for n,f in weights.items())
    for t in range(1,N):
     for u in range(1,min(D,(N-1)//t)+1):
        if not mu(u)*mu(t) or gcd(u,t)>1:continue
        vsum=sum(mu(v)*phi(v)/v*log(N/(u*v)) for v in range(N//(2*u)+1,(N-1)//u+1) if gcd(v,u*t)==1)
        wsum=sum(mu(w)*log(N/(u*w*t))*float(sum(f for n,f in weights.items() if n%(u*w)==0)) for w in range(N//(2*u*t)+1,min((N-1)//(u*t),D//u)+1) if gcd(w,u*t)==1)
        alt+=mu(u)**3*phi(u)/u/t*vsum*wsum
    assert abs(direct-alt)<1e-9,(N,h,M,D,direct,alt)
    cases+=1
print(cases,"exact Haar zero-average and numerical double Mobius factorization checks passed")
