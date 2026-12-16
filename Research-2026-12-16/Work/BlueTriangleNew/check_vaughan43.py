from math import gcd
N=1500
def data(n):
 m=n
 sign=1
 primes=[]
 for p in range(2,n+1):
  if m==1:break
  if m%p==0:
   primes.append(p)
   m//=p
   sign*=-1
   if m%p==0:sign=0
   while m%p==0:m//=p
 return sign,primes
a=[(0,[])]+[data(i) for i in range(1,N+1)]
mu=[v[0] for v in a]
div=[[] for _ in a]
for i in range(1,N+1):
 for j in range(i,N+1,i):div[j].append(i)
# Check the coefficient of each formal log p, all at once by the convolution log=1*Lambda.
num=0
for U,V in [(1,1),(5,17),(17,5),(13,13),(29,31)]:
 for n in range(V+1,N+1):
  poly={}
  for x in div[n]:
   for r in div[n//x]:
    if len(a[r][1])!=1:continue
    p=a[r][1][0]
    poly[p]=poly.get(p,0)+mu[x]*((x<=U)-(x<=U and r<=V)+(x>U and r>V))
  assert all(c==int(len(a[n][1])==1) for c in poly.values())
  num+=1
print(num,'Vaughan identities')
num=0
for g in range(1,75):
 for i in range(1,10):
  for j in range(1,10):
   if gcd(i,j)>1:continue
   for r in div[g*i]:
    if len(a[r][1])>1:continue
    for s in div[g*j]:
     if len(a[s][1])>1:continue
     y=g
     for p in a[r][1]+a[s][1]:
      while y%p==0:y//=p
     x=g//y
     assert (x*i)%r==0 and (x*j)%s==0
     m=x*i//r
     n=x*j//s
     assert mu[g*i//r]*mu[g*j//s]==mu[m]*mu[n]*mu[y]**2*(gcd(y,m*n)==1)
     num+=1
print(num,'common divisor identities')
