"""Small finite checks only. No numerical test proves the asymptotic bound."""
from cmath import exp,pi
from math import gcd,log
from fractions import Fraction as F
def e(t): return exp(2j*pi*t)
def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p; z=-z
            if n%p==0:return 0
    return z

nfilter=0
for m in range(2,81):
    for n in range(2,81):
        u=gcd(m,n)
        for Z in [2,3,7,11,19]:
            assert (u>=Z)==sum(mu(d) for g in range(Z,u+1) if u%g==0
                              for d in range(1,u//g+1) if u%(g*d)==0)
            nfilter+=1
print("exact gcd filters",nfilter)
for eps in [F(1,7),F(1,12),F(1,32),F(1,100),F(1,300)]:
    j=int(8/eps)+1; D=2**j; c=eps/(10*D); delta=c/10
    assert eps-delta-c>eps/2 and 1-j*(eps-delta)<-1
    assert j*c<F(1,12)
    assert eps/D>c and F(1,D-2)>c and (F(5,6)-j*c)*2/D>c
    assert c-delta>delta/2
print("rational derivative exponent checks",5)
N,H,cut=173,11,38
pr=[p for p in range(3,151) if all(p%i for i in range(2,p))]
def w(h): return e(h/37)/(1+(h/H)**4)
def A(g,d,u,side):
    if g*d*u/N>1.4:return 0
    return (1-g*d*u/(2*N))*sum(log(p)*e(side*p/13) for p in pr
                           if u%p==0 and 2<=g*d*(u//p)<=23+side)
for d,G,M in [(1,5,5),(2,4,4),(3,3,1),(2,6,3)]:
    U=2*N//(G*d)+1; J=range(G,G+M); ll=range(M)
    R=range(1,U+1)
    ts=[(g,t,w(g*d*t-N)) for g in J for t in range(2,2*U+1) if abs(g*d*t-N)<=cut]
    true=sum(weight*A(g,d,u,1)*A(g,d,t-u,2) for g,t,weight in ts
                                  for u in R if 1<=t-u<=U)
    L=2*U+1
    def ft(side):
        return [[sum(A(g,d,u,side)*e(-l*g/M) for g in J)/M for u in R] for l in ll]
    aa,bb=ft(1),ft(2)
    alt=0j
    for k in range(L):
        def ev(a):return [sum(x*e(k*u/L) for u,x in zip(R,row)) for row in a]
        x,y=ev(aa),ev(bb)
        z=[sum(weight*e(-k*t/L+i*g/M) for g,t,weight in ts) for i in ll]
        alt+=sum(x[l]*y[i]*z[(l+i)%M] for i in ll for l in ll)/L
    assert abs(alt-true)<1e-8
    print('true-prime two DFT identity d G M',d,G,M,'error',format(abs(alt-true),'.2g'))

