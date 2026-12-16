"""Directed integer interval certificate for EE, no packages or external data."""
from math import gcd
S=10**16
class I:
    def __init__(self,l,u=None):
        self.l,self.u=(l,l) if u is None else (l,u)
    def __add__(a,b):
        return I(a.l+b.l,a.u+b.u)
    def __sub__(a,b):
        return I(a.l-b.u,a.u-b.l)
    def __mul__(a,b):
        p=[x*y for x in (a.l,a.u) for y in (b.l,b.u)]
        return I(min(p)//S,-((-max(p))//S))
    def __repr__(a):return f"[{a.l},{a.u}]/{S}"
def q(a,b=1):
    assert b>0
    return I(a*S//b,-((-a*S)//b))
def lg(a,b):
    assert b<=a<=2*b
    t=q(a-b,a+b)
    z=q(0)
    v=t
    for k in range(20):
        z=z+v*q(2,2*k+1)
        v=v*t*t
    return z+I(0,(q(3)*v).u)
def sf(n):
    return all(n%(p*p) for p in range(2,n+1) if p*p<=n)
P=2000
pr=[n for n in range(2,P+1) if all(n%i for i in range(2,n) if i*i<=n)]
def prod(seq):
    x=q(1)
    for y in seq:x=x*y
    return x
def R(w,j):
    assert w<=P
    return prod(q(p,p+j) for p in pr if w%p==0)
tail=I(q(P-1,P).l,S)
rho=lg(2,1)*lg(2,1)*q(1,2)*prod(q(p*p-1,p*p) for p in pr)*tail
C=rho*rho*prod(q((p+1)**2-1,(p+1)**2) for p in pr)*tail
def V(a,b,w):
    assert a%b and a%(2*b)
    return [(i,lg(a,i*b)*q(1,i)) for i in range(a//(2*b)+1,a//b+1)
             if sf(i) and gcd(i,w)==1]
def T(r,s):
    A=q(0)
    for b in set([1,r]):
        for c in set([1,s]):
            w=(r//b)*(s//c)
            Y,Z=V(50*b,27,w),V(50*c,23,w)
            J=C*R(w,2)
            for i,t in Y+Z:J=J-rho*R(w*i,1)*t
            for i,t in Y:
                for j,v in Z:
                    if gcd(i,j)==1:J=J+t*v
            A=A+J*q((1 if b==1 else -1)*(1 if c==1 else -1))
    return A
a,b,c=[[T(r,s) for s in (1,5,11)] for r in (1,3,7)]
d=a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
print(a,b,c,d,sep="\n")
assert d.u < q(-1,100000).l
assert a[0].u < q(-1,25).l

