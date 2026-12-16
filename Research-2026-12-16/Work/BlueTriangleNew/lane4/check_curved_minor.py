from fractions import Fraction as F
from math import gcd,lcm
from itertools import product
# Exact exponent checks and Gram identity. Not proof of analytic estimates.
p=F(20,49); b=F(74,49); q=F(10,37)
assert p==b*q and 2-2*b<-1 and 3*p+2*q-1<F(4,5)
assert p+2*q<1 and q<F(3,10)
assert F(74,10)/100+F(1,100)<F(1,6)
assert F(1,3)-F(4,48)==F(1,4)
phi=[sum(gcd(j,i)==1 for j in range(1,i+1)) for i in range(100)]
for d,e in product(range(1,100),repeat=2):
    assert sum(phi[r] for r in range(1,min(d,e)+1) if not d%r and not e%r)==gcd(d,e)
    assert F(d*e,lcm(d,e))==gcd(d,e)
    for m in [1,2,5]:
        assert F(d*e,(lcm(d,e)*m)**2)==F(gcd(d,e)**2,d*e*m*m)
print('PASS exact exponent tests, 9801 conductor pairs, 29403 multiplicity identities.')

