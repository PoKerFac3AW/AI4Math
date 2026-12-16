"""Exact finite class and congruence checks plus a DFT sign test."""
from fractions import Fraction as F
from math import gcd, sqrt, pi
from cmath import exp
def e(x):return exp(2j*pi*x)
count=0
for N in (45,73,108):
    Q=int(sqrt(N));z=[0]+[F((n*3*n+n+1)%11-5,3) for n in range(1,N+1)]
    for q in range(Q,2*Q):
        nlist=range(1,N+1)
        avg=[sum(z[n] for n in nlist if n%q==a)/sum(n%q==a for n in nlist) for a in range(q)]
        b=[v-sum(z)/N for v in avg]
        y=[0]+[z[n]-b[n%q] for n in nlist]
        def conv(f,r):return sum(f[n]*f[r-n] for n in nlist if 1<=r-n<=N)
        four=[sum(float(y[n])*e(n*k/(2*N)) for n in nlist) for k in range(2*N)]
        for l in [-2,-1,0,1,2]:
            r=N-l*q
            assert abs(sum(four[k]**2*e(-k*N/(2*N))*e(l*q*k/(2*N)) for k in range(2*N))/(2*N)-float(conv(y,r)))<1e-7
            assert conv(y,r)-conv(z,r)==sum(b[n%q]*b[(N-n)%q]-2*z[n]*b[(N-n)%q] for n in nlist if 1<=r-n<=N)
            count+=1
print(count,"shifted DFT and exact periodic-class corrections passed")
for N in range(40,150):
    Q=int(sqrt(N))
    for l in [-7,-4,-1,1,4,7]:
        for d in range(1,50):
            g=gcd(l,2*d)
            true=sum((N-l*q)%(2*d)==0 for q in range(Q,2*Q))
            expected=F(Q*g,2*d) if N%g==0 else F(0)
            assert abs(true-expected)<=1
print("32340 progression density checks passed")
