from math import log,log1p,ceil,factorial
from fractions import Fraction as F
from itertools import combinations_with_replacement
def check(x):
    n=len(x)
    c=[x.count(t)-1 for t in range(1,n+1)]
    gap=F(1)
    for i,a in enumerate(x,1):
        for j in range(i+1,n+1):
            k=j-i; d=x[j-1]-a
            gap*=F(k)/(d or F(1,4))*F(k+1,k)**(d-k)
        gap*=F(factorial(a-1)*factorial(n-a),factorial(i-1)*factorial(n-i))*F(i,n+1-i)**(i-a)
    D=sum(v*v for v in c)
    lhs=F(4)**D
    for q in range(2,n):
        p=next(t for t in range(2,q+1) if q%t==0)
        a=q
        while a%p==0:a//=p
        if a==1:lhs*=F(p)**(D-sum(sum(c[r::q])**2 for r in range(q)))
    assert gap**2==lhs and lhs>=1
    return 1
print(sum(check(x) for n in range(1,9) for x in combinations_with_replacement(range(1,n+1),n)))
