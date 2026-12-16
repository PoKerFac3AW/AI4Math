from itertools import product
count=0
for P in [4,8]:
 for y in product((-1,0,1),repeat=P):
  if sum(y): continue
  def d(x,i,h):return sum(x[i:i+h//2])-sum(x[i+h//2:i+h])
  def delta(x,i,h):return d(x,i+h//2,h//2)-d(x,i,h//2)
  g=y[::-1]
  a=c=0
  for h in (4,8):
   for i in range(0,P-h+1,h):
    a+=d(y,i,h)*delta(g,i,h)-d(g,i,h)*delta(y,i,h)
    c+=d(y,i,h)*delta(y,P-i-h,h)
  assert a==2*c
  count+=1
print(count,'zero-sum cases OK')
from random import Random
from fractions import Fraction as F
from collections import defaultdict
rng=Random(7112)
def coeff(y):
 return {(i,h):d(y,i,h) for k in range(1,len(y).bit_length()) for h in [1<<k] for i in range(0,len(y),h)}
for trial in range(2000):
 P=1<<rng.randint(2,9)
 y=[rng.randint(-10,10) for i in range(P)]
 c=coeff(y)
 a=coeff([x+z for x,z in zip(y,y[::-1])])
 b=coeff([x-z for x,z in zip(y,y[::-1])])
 C=defaultdict(int)
 T=defaultdict(int)
 for (j,r),v in c.items():
  for g in range(1,(P//r).bit_length()):
   h=r<<g
   i=j//h*h
   sign=1 if j-i<h//2 else -1
   C[g]+=sign*c[i,h]*c[P-r-j,r]
   T[g]+=sign*(a[i,h]*b[j,r]-b[i,h]*a[j,r])
 assert all(4*v==T[g] for g,v in C.items())
 assert 4*sum(F(v*v,1<<g) for g,v in C.items())<=sum(x*x for x in a.values())*sum(x*x for x in b.values())
print('2000 joint Bessel tests OK')
