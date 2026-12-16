from math import gcd,pi
from cmath import exp
def e(x):return exp(2j*pi*x)
def mu(n):
 s=1
 for p in range(2,n+1):
  if n%p==0:
   n//=p
   s=-s
   if n%p==0:return 0
 return s
def ch(q,x):
 if q==1:return 1
 if q==3:return [0,1,-1][x%3]
 return [0,1,1j,-1j,-1][x%5]
cnt=0
for q in (1,3,5):
 for m in range(1,25):
  d=q*m
  for k in (101,203):
   for n in (-7,-2,0,1,11):
    lhs=sum(ch(q,k+s)*e(n*s/d) for s in range(d) if gcd(k+s,d)==1)
    tau=sum(ch(q,t)*e(t/q) for t in range(q))
    rhs=0j
    for v in range(1,d+1):
     if d%v or gcd(v,q)>1:continue
     step=d//(q*v)
     if n%step:continue
     rhs+=mu(v)*ch(q,v)*step*tau*complex(ch(q,n//step)).conjugate()*e(-n*k/d)
    assert abs(lhs-rhs)<1e-8,(q,d,k,n,lhs,rhs)
    cnt+=1
print(cnt,"induced character and Gauss checks")
