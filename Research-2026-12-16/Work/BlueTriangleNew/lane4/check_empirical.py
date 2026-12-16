"""Exact discrete algebra with rational stand-ins for logarithms.
Not an asymptotic test and not an approximation to the infinite Euler product.
"""
from fractions import Fraction as F
from math import prod
M=160
ps=[p for p in range(2,M+1) if all(p%d for d in range(2,p))]
theta=[F(0)]*(M+1);B=theta.copy()
for p in ps:
    theta[p]=F(p+2,p+1)
    x=p*p
    while x<=M:
        B[x]=theta[p];x*=p
z=[F(0)]+[theta[i]-1 for i in range(1,M+1)]
w=[x+y for x,y in zip(z,B)]
E=[sum(z[:i+1]) for i in range(M+1)]
def conv(a,t):return sum(a[i]*a[t-i] for i in range(1,t))
def b(d):
    if d%2==0 or any(d%(p*p)==0 for p in ps):return F(0)
    return prod(F(1,p-2) for p in ps if p>2 and d%p==0)
C2=F(2,3)
S=[F(0)]+[2*C2*prod(F(p-1,p-2) for p in ps if p>2 and r%p==0) if r%2==0 else F(0) for r in range(1,M+1)]
Q=Q0=QB=emp=correction=0
for N in range(2,M+1):
    Q+=conv(w,N);Q0+=conv(z,N);QB+=conv(B,N)
    t=N-1
    assert Q==Q0+2*sum(B[n]*E[N-n] for n in range(1,N+1))+QB
    assert sum(S[:N+1])==2*C2*sum(b(d)*(N//(2*d)) for d in range(1,N//2+1))
    emp+=conv(theta,N)-S[N]*(E[t]+t)**2/t
    correction+=(S[N]-1)*(t+2*E[t])+S[N]*E[t]**2/t
    assert Q0==emp+correction
    intervals=[(N-p*p,N-p*p+p) for p in ps if p*p<=N]
    assert all(0<=x<y<=N for x,y in intervals)
    assert all(b<=c for (a,b),(c,d) in zip(intervals[1:],intervals))
print("159 exact prefixes: powers, singular floors, empirical correction and disjoint intervals passed")
