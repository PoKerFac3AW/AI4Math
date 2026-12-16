"""Arithmetic unit tests for LongPairLocal.md (not a proof of asymptotic estimates)."""
from fractions import Fraction as Q
from math import gcd, prod, ceil
from functools import lru_cache

@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1,n+1) if n%i==0)
def prime(n):
    return n>=2 and len(divisors(n))==2
@lru_cache(None)
def mu(n):
    ps=[d for d in divisors(n) if prime(d)]
    return (-1)**len(ps) if prod(ps)==n else 0
@lru_cache(None)
def phi(n):
    return sum(gcd(a,n)==1 for a in range(1,n+1))
@lru_cache(None)
def c(d,u):
    return sum(b*mu(d//b) for b in divisors(d) if u%b==0)
@lru_cache(None)
def harmonic(n):
    return sum((Q(1,k) for k in range(1,n+1)),Q(0))
def valuation(l,m):
    j=0
    while m%l==0:
        j+=1
        m//=l
    return j

t=0
for d in range(1,101):
    q=prod(l for l in divisors(d) if prime(l))
    s=d//q
    for xt in range(4,121):
        x=Q(xt,3)
        M=ceil(x)-1
        lhs=sum((Q(c(d,m),m) for m in range(2,M+1)),Q(0))
        rhs=mu(q)*sum((mu(e)*harmonic(M//(s*e)) for e in divisors(q)),Q(0))-mu(d)
        assert lhs==rhs
        if d==1: assert lhs==harmonic(M)-1
        t+=1
print('strict endpoints and exact harmonic identities:',t)
t=0
for m in range(2,26):
    for n in range(2,26):
        for r in range(1,55):
            for l in (2,3,5,7):
                v=valuation(l,gcd(m,n))
                z=l**v
                # More than one order past the common l-part contributes zero.
                lhs=sum((Q(c(l**j,r)*c(l**j,m)*c(l**j,n),phi(l**j)**2)
                         for j in range(v+3)),Q(0))
                if r%z:
                    assert lhs==0
                else:
                    a,b,u=m//z,n//z,r//z
                    ct=sum((a*x+b*y-u)%l==0 for x in range(1,l) for y in range(1,l))
                    assert lhs==Q(z*l*ct,(l-1)**2)
                t+=1
print('local gcd factors versus direct unit-residue pair counts:',t)
for h in (Q(0),Q(1,6)):
    Y=h+Q(1,24)
    M=h+Q(1,12)
    assert Y<=Q(5,24) and M-Y==Q(1,24)
    assert 1+h-Y < 1-Q(1,32)
    assert 1+h-M < 1-Q(1,32)
    assert 2*h<1-Q(1,32)
print('uniform exponents checked at both endpoints, power margin 1/32')
print('PASS. No claim that actual primes satisfy a Hardy-Littlewood asymptotic.')
