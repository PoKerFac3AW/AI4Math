"""Numerical finite DFT checks plus exact class-mean identities."""
from fractions import Fraction as F
from cmath import exp,pi
from math import gcd
def e(t):return exp(2j*pi*t)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return sum(abs(a)**2 for a in x)
count=0
for N in [11,19,24,31,56,77]:
    ns=range(1,N+1)
    z=[F((u*u*17+u+3)%19-7,5) for u in ns]
    def tri(x,y):
        s=[0]
        for v in y:s.append(s[-1]+v)
        return sum(x[u-1]*s[N-u] for u in ns)
    def ft(x,a,q):return sum(float(b)*e(a*n/q) for n,b in zip(ns,x))
    for q in range(1,N+1):
        A=range(1,q)
        sizes=[sum(n%q==r for n in ns) for r in range(q)]
        sums=[sum(z[n-1] for n in ns if n%q==r) for r in range(q)]
        P=[(q*sums[n%q]-sum(z))/N for n in ns]
        D=[(1-F(q*sizes[n%q],N))*sums[n%q]/sizes[n%q] for n in ns]
        w=[zz-p-d for zz,p,d in zip(z,P,D)]
        assert all(sum(w[n-1] for n in ns if n%q==r)==F(sizes[r],N)*sum(z) for r in range(q))
        assert tri(w,w)==tri(z,z)-2*tri(z,P)-2*tri(z,D)+tri(P,P)+tri(D,D)+2*tri(P,D)
        assert norm(D)<=F(q,N)**2*norm(z)
        V=[0]+[ft(z,a,q) for a in A]
        R=[ft(P,a,q)-V[a] for a in range(q)]
        assert norm(R)<=(q/N)**2*norm(V)+1e-6
        for f in [z,P]:
            direct=tri(f,P)
            fourier=sum(V[a]*(float(sum(f))-e(-a*N/q)*ft(f,a,q))/(e(a/q)-1) for a in A)/N
            assert abs(complex(direct)-fourier)<1e-7
        count+=1
print(count,"moduli: exact class means, unequal periods, triangle expansion and signed Fourier endpoint passed")
for Q in range(1,100):
    assert all(sum(q%t==0 for q in range(Q,2*Q))*t<=2*Q for t in range(2,2*Q+1))
print("99 denominator multiplicity budgets passed")
