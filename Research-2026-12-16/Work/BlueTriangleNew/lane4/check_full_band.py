"""Exact tests accompanying FullBand6.md. No external libraries or floats."""
from fractions import Fraction as F
from math import prod, comb
from itertools import combinations_with_replacement

# Piecewise linear exponent inequalities: test all vertices, not a sampled mesh.
hstar=F(2,15)
def cap(h):return min(F(1,2)-F(3,4)*h,F(2,3)-2*h)
assert F(1,2)-F(3,4)*hstar==F(2,3)-2*hstar
for h in [F(0),hstar,F(1,6)]:
    r0=F(1,2)-h
    r=cap(h)
    assert 2*r0>=F(2,3)
    assert r>=r0 and r<=F(1,2)
    assert F(1,3)+h+r<1
    assert F(1,2)+r+F(3,4)*h<=1
    assert F(1,2)+F(3,4)*r+F(3,2)*h<=1
    assert h-r0/2<=0
    assert 2*h<F(1,2)
    print('vertex h, old cutoff exponent, new cutoff exponent:',h,r0,r)
assert cap(F(1,10))==F(17,40)
assert F(1,2)-F(7,13*32)==F(201,416)
assert 2*18+(-32) > 18-16  # top P6 log exponent versus top P0
assert -18-(18-16)/2==-19
assert F(31,4)-24+6 < 0 and -8+6<0
print('top endpoint P0=N^(1/3)*L^2; P6=N^(1/3)*L^4, up to floors')
print('post-summation log powers:',-8+6,F(31,4)-32+6,F(31,4)-24+6)

# Signed coefficient uniqueness and unit progression subtraction on finite samples.
N=2**24
s=8
assert all(2*comb(3,j)*s**j < N for j in (1,2,3))
ps=[prod(N+x for x in v) for v in combinations_with_replacement(range(-s,s+1),3)]
assert len(ps)==len(set(ps))
print('distinct signed triple products:',len(ps))
for p in (5,7,11,13):
    for a in range(1,p):
        for b in range(1,p):
            for m0 in range(-10,11):
                for length in (0,1,3,5,11,17,40,77):
                    ms=range(m0,m0+length)
                    u=sum((m*a-b)%p==0 for m in ms)
                    z=sum(m%p!=0 for m in ms)
                    assert abs(F(u)-F(z,p-1))<=1
print('unit-progression cancellation tested including incomplete and shifted intervals')
print('all exact checks passed; this does not formalize the analytic argument')
