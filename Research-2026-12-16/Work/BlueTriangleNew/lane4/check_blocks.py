"""Finite algebra checks only, not proof of any asymptotic bound."""
from fractions import Fraction as F
from math import gcd
from cmath import exp,pi
def mu(n):
    k=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:return 0
            k=-k
    return k
def phi(n):return sum(gcd(a,n)==1 for a in range(n))
s=0
for R in range(2,28):
 for q in range(1,16):
    ds=[d for d in range(1,R+1) if gcd(d,q)==1 and mu(d)]
    G=sum(F(1,phi(r)) for r in ds)
    y={r:F(mu(r),phi(r))/G for r in ds}
    w={d:d*sum(mu(r//d)*y[r] for r in ds if r%d==0) for d in ds}
    assert w[1]==1
    assert sum(w[d]*w[e]*gcd(d,e)/(d*e) for d in ds for e in ds)==1/G
    s+=1
print(s,'exact upper sieve quadratic form checks')
def e(x):return exp(2j*pi*x)
s=0
for n in [37,64,85]:
 Q=int(n**.5)
 f=[0]+[i*i%13-6 for i in range(1,n+1)]
 Fk=[sum(f[u]*e(k*u/(2*n)) for u in range(1,n+1)) for k in range(2*n)]
 def C(r):return sum(f[u]*f[r-u] for u in range(1,n+1) if 1<=r-u<=n)
 for m in (n,3*n//4):
  for b in range(1,Q+1):
   for l in [-1,0,1]:
    left=sum(C(m-j-l*q) for j in range(b) for q in range(Q,2*Q))
    right=sum(Fk[k]**2*e(-m*k/(2*n))*sum(e(k*j/(2*n)) for j in range(b))*sum(e(k*l*q/(2*n)) for q in range(Q,2*Q)) for k in range(2*n))/(2*n)
    assert abs(left-right)<1e-7
    s+=1
print(s,'shifted hard-block Fourier checks')
