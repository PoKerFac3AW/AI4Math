from fractions import Fraction as F
from math import gcd
from itertools import product
def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p; z=-z
            if n%p==0:return 0
    return z
def div(n):return [k for k in range(1,n+1) if n%k==0]
def ram(k,u):return sum(d*mu(k//d) for d in div(k) if u%d==0)
h=F(1,32);r=F(11,100);s=F(16,100);p=F(3,10);z=F(8,25)
assert r+h-s<-F(1,200) and r+h-p/2<-F(1,200)
assert s+r+2*p<1 and 1-s-r-p>F(1,5)
assert max(h+F(1,2)+r+p,h+F(2,3)+(r+p)/2,h+F(5,6))<1
assert 3*z<1 and r*z>h
print("exact scale margins before o(1)",p/2-r-h,s-r-h,r*z-h)
W=2*3*5*7*11
cnt=0; nonzero=0
for m,n in product(range(2,91),repeat=2):
    if gcd(m,n)>1:continue
    for R in [3,9,17,37]:
        pairs=[(d,e) for d in div(m) for e in div(n) if W%(d*e)==0]
        missing=sum(mu(d)*mu(e) for d,e in pairs if d*e>R)
        crossing=sum(R<d*e<=11*R for d,e in pairs)
        assert abs(missing)<=len(div(m))*len(div(n))*crossing
        assert missing+sum(mu(d)*mu(e) for d,e in pairs if d*e<=R)==int(gcd(m*n,W)==1)
        cnt+=1;nonzero+=int(missing!=0)
print(cnt,"truncated wheel cases;",nonzero,"nonzero signed remainders")
cnt=0
for R in (3,5,9,14):
    for u in range(1,150):
        val=sum(F(mu(d)*(u-2*d),d) for d in range(1,R+1) if u%d==0)
        other=sum(ram(k,u)*sum(F(mu(d)*(u-2*d),d*d) for d in range(k,R+1,k)) for k in range(1,R+1))
        assert val==other
        cnt+=1
print(cnt,"variable-weight divisor expansions passed")
