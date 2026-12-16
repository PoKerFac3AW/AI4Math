"""Finite algebra checks only. No test proves a prime asymptotic."""
from fractions import Fraction as F
from math import gcd,lcm
def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p; z=-z
            if n%p==0:return 0
    return z
def div(n):return [x for x in range(1,n+1) if n%x==0]
def ram(k,u):return sum(d*mu(k//d) for d in div(k) if u%d==0)
pr=[p for p in range(2,351) if all(p%i for i in range(2,p))]
def power(p):
    q=p
    while q<=350:
        yield q
        q*=p
for P,Q in [(5,15),(7,31),(11,11)]:
    for u in range(1,351):
        for p in pr:
            true=int(p>P and u%p==0)
            allpowers=sum(1 for q in power(p) if u%q==0)
            low=sum(F(sum(ram(k,u) for k in div(q)),q) for q in power(p)
                    if q<=Q and p<=P)
            tail=sum(1 for q in power(p) if q>p and q>Q and u%q==0)
            assert true==allpowers-low-tail
print("prime-by-prime exact label expansion passed for 3 cuts and 350 integers each")
for k in range(1,17):
    for l in range(1,17):
        m=lcm(k,l)
        for t in range(1,18):
            a=sum(ram(k,u)*ram(l,t-u) for u in range(m))
            assert a==(m*ram(k,t) if k==l else 0)
print("4352 Ramanujan diagonal/off-diagonal checks passed")
for g in range(1,401):
    f=lambda h: 0 if h==1 else (h*h%19)-9
    assert sum(sum(mu(s//h)*f(h) for h in div(s)) for s in div(g))==f(g)
print("400 weighted exact gcd inversions passed")
for eps in [F(1,7),F(1,12),F(1,32),F(1,100),F(1,300)]:
    eta=eps/100
    assert max(eta-eps/13,eta-F(1,12))<=-eps/20
    assert F(1,3)-eta>F(1,4)
    assert F(3,16)-F(1,6)>eta
print("5 rational uniform scale checks passed")
