"""Reproducible elementary checks. No third-party packages. Not a formal proof."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod, comb
from collections import Counter

j=14
a=F(7,13)
h=F(1,32)
r0=F(1,2)-h
r1=F(1,2)-a*h
assert r0==F(15,32) and r1==F(201,416)
assert j*h < r0 and F(j,16)<1
assert F(11,12)<2*r0
assert 2*F(1,12)+h+F(3,2)*r1<1
assert F(1,2)+r1+a*h==1
assert F(3,4)+r1/2+(F(j,4)-F(2*j-4,4)*a)*h == 1
assert F(j,4)-F(2*j-4,4)*a==a/2
assert -16+F(11,4)+1+2+3 < 0 and -32+2+1+2+3<0
assert h < r0/2 and r1+h<1
print('R powers at H=N^(1/32):',r0,r1)
print('H^14 magnitude:', j*h, '<',r0)
print('base-N coefficient exponent upper bound:',F(j,16))
print('Type I maximum power:',2*F(1,12)+h+F(3,2)*r1)
print('Type II powers: both branches 1; log remainders after all dyadic sums:',
      -32+2+1+2+3,-16+F(11,4)+1+2+3)
# Exact finite witness of signed-shift product uniqueness and the divisor count.
N=2**128
span=2
assert max(2*comb(j,k)*span**k for k in range(1,j+1))<N
products=[prod(N+x for x in t)
          for t in combinations_with_replacement(range(-span,span+1),j)]
assert len(products)==len(set(products))
print('Signed multiset products verified:',len(products))
# For R>N^(1/3), 45 different prime factors would multiply to >N^15.
assert 2*(2*N)**14 < N**15
print('Nonzero product difference has at most 44 prime factors > N^(1/3) for N>2^15.')
# Exact formal logarithms represented as vectors of prime exponents.
def factor(n):
    v=Counter()
    p=2
    while p*p<=n:
        while n%p==0:
            v[p]+=1
            n//=p
        p+=1
    if n>1:
        v[n]+=1
    return v
def mu(n):
    v=factor(n)
    return 0 if any(c>1 for c in v.values()) else (-1)**len(v)
def lam(n):
    v=factor(n)
    return Counter({next(iter(v)):1}) if len(v)==1 else Counter()
def divs(n):
    return [d for d in range(1,n+1) if n%d==0]
def add(c,v,m=1):
    for p,k in v.items():
        c[p]+=m*k
for D in (1,2,5,10):
    for n in range(1,501):
        c=Counter()
        if n<=D:
            add(c,lam(n))
        for d in divs(n):
            if d<=D:
                add(c,factor(n//d),mu(d))
                for ell in divs(n//d):
                    if ell<=D:
                        add(c,lam(ell),-mu(d))
            else:
                for ell in divs(n//d):
                    if ell>D:
                        add(c,lam(ell),mu(d))
        assert {p:k for p,k in c.items() if k}==dict(lam(n))
print('Vaughan identity checked exactly on 2,000 (threshold,n) pairs.')
print('All elementary checks passed. Analysis remains a paper derivation, not Lean.')
