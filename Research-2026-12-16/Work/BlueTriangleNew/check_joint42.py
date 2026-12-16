"""Small finite regression for both signs and frequencies divisible by p."""
from cmath import exp,pi
from random import Random
rng=Random(42)
pr=[11,13,17,19,23,29,31]
def e(x,p):return exp(2j*pi*(x%p)/p)
cases=0
for sign in [-1,1]:
 for L in range(1,10):
  ix=[(sign*d,l) for d in range(1,9) for l in range(-314,-314+L)]
  w={i:complex(rng.random(),rng.random()) for i in ix}
  for p in pr:
   s=[sum(w[d,l]*e(l*d*x,p) for d,l in ix) for x in range(p)]
   f=[sum(w[d,l]*e(l*d*pow(u,-1,p),p) for d,l in ix) for u in range(1,p)]
   t=sum(w[d,l]*e(l*n,p) for d,l in ix for n in range(1,p))
   assert abs(sum(f)-t)<1e-8
   lhs=sum(abs(z)**2 for z in f)/p
   rhs=sum(w[d,l]*w[a,b].conjugate() for d,l in ix for a,b in ix if (d*l-a*b)%p==0)
   assert abs(lhs+abs(s[0])**2/p-rhs)<1e-8
   cases+=1
print(cases,"finite mean and collision checks passed")
