from fractions import Fraction
def run(m):
 global calls,best
 calls=0;best=(Fraction(0),[])
 mask=(1<<m)-1
 target=Fraction(21*(m-1),10*m)
 def dfs(xs,sums,res,val):
  global calls,best
  calls+=1
  if val>best[0]:best=(val,xs)
  if val>target:raise ValueError((m,xs,val))
  remain=m-res.bit_count()
  A=xs[0]*m
  if not remain:return
  choices=[a for a in range(xs[-1]+1,A) if not (sums>>a&1 or res>>((-a)%m)&1)]
  # every pair must have a difference not already attainable
  gap=1
  while sums>>gap&1:gap+=1
  # exact upper through fixed scaling and rounding upwards
  tot=0;cnt=0;prev=-gap
  for a in choices:
   if a>=prev+gap:
    tot+=(10**10+a-1)//a;prev=a;cnt+=1
    if cnt>=remain:break
  if tot*target.denominator*val.denominator<=(target.numerator*val.denominator-val.numerator*target.denominator)*10**10:return
  for a in choices:
   if (target-val)*a>=remain:break
   k=a%m
   dfs(xs+[a],sums|sums<<a,res|((res<<k|res>>(m-k))&mask),val+Fraction(1,a))
 for a in range(1,m+1):
  if sum(Fraction(1,j) for j in range(a,a+m-1))<=target:break
  if a%m:dfs([a],1|1<<a,1|1<<(a%m),Fraction(1,a))
 print('excluded',m,'visited',calls,flush=True)
for m in range(2,85):run(m)
