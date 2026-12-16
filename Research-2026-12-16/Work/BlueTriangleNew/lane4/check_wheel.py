"""Finite arithmetic identities for CoprimeWheel.md. No asymptotic test."""
from math import gcd
def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p; z=-z
            if n%p==0:return 0
    return z
def div(n):return [x for x in range(1,n+1) if n%x==0]
def ram(k,u):return sum(d*mu(k//d) for d in div(k) if u%d==0)
def phi(n):return ram(n,0)
for D in range(1,20):
    for k in range(1,36):
        j=k//gcd(k,D)
        for a in range(1,31):
            assert ram(k,D*a)*phi(j)==ram(j,a)*phi(k)
print("19950 exact conductor reductions passed")
for D in range(1,19):
    for j in range(1,20):
        ks=[k for k in range(1,D*j+1) if k//gcd(k,D)==j]
        for u in range(1,45):
            assert sum(ram(k,u) for k in ks)==(D*ram(j,u//D) if u%D==0 else 0)
print("15048 complete additive lifts passed")
cnt=0
for W in [6,30,210,2310]:
    boxes=[(d,e,mu(d)*mu(e)) for d in div(W) for e in div(W) if d>1 and e>1 and gcd(d,e)==1]
    assert all(W%(d*e)==0 for d,e,c in boxes)
    for m in range(2,91):
        for n in range(2,91):
            if gcd(m,n)>1:continue
            assert sum(c for d,e,c in boxes if m%d==n%e==0)==int(gcd(m,W)>1 and gcd(n,W)>1)
            cnt+=1
print(cnt,"exact wheel union tests passed")
cnt=0
for d in range(2,11):
    for e in range(2,11):
        if gcd(d,e)>1:continue
        for m in range(2,71):
            for n in range(2,71):
                z=0
                for s in div(gcd(m,n)):
                    D=d//gcd(d,s); E=e//gcd(e,s)
                    assert gcd(D,E)==1
                    if m%(s*D)==n%(s*E)==0:z+=mu(s)
                assert z==int(m%d==0 and n%e==0 and gcd(m,n)==1)
                cnt+=1
print(cnt,"scaled Mobius intersection tests passed")
