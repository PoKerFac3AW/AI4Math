"""Finite checks only: DFT Gauss induction, signs at singleton boundaries."""
from math import gcd, pi
from cmath import exp
from fractions import Fraction as F
def e(x):return exp(2j*pi*x)
def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p; z=-z
            if n%p==0:return 0
    return z
def div(n):return [k for k in range(1,n+1) if n%k==0]
def chi(x,r):
    if gcd(x,r)>1:return 0
    if r==4:return 1 if x%4==1 else -1
    if r==8:return 1 if x%8 in [1,7] else -1
    if r==9:return e([1,2,4,8,7,5].index(x%9)/6)
    return 1 if pow(x,(r-1)//2,r)==1 else -1
count=0
for r in [3,4,5,7,8,9]:
    for m in range(1,25):
        t=r*m
        for a in range(t):
            if gcd(a,t)>1:continue
            gauss=sum(chi(x,r)*e(x*a/t) for x in range(t) if gcd(x,t)==1)
            target=mu(m)*chi(m,r)*sum(chi(y,r)*e(y*a/r) for y in range(r))
            assert abs(gauss-target)<1e-8
            count+=1
print(count,"Gauss inductions including nonsquarefree conductors passed")
cnt=0
for W in [2,6,30,210]:
    for m in range(1,71):
        for n in range(1,71):
            if gcd(m,n)>1:continue
            x=(1-(m==1)-(n==1)+(m==1 and n==1))
            a=sum(mu(d) for d in div(W) if m%d==0)
            b=sum(mu(d) for d in div(W) if n%d==0)
            assert x*a*b==int(m>=2 and n>=2 and gcd(m*n,W)==1)
            cnt+=1
print(cnt,"two-sided wheel and singleton sign tests passed")
h=F(1,6);th=h/400
assert F(3,10)+th<F(31,100)
assert 2*(F(3,8)+th)<F(4,5)
assert F(1,2)+h+F(31,100)<1
assert F(2,3)+h+F(31,200)<1
assert h+th<F(1,4)
assert F(13,2)+1-18 < -8
print("6 scale inequalities passed")
