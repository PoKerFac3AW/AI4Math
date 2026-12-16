from math import sqrt,log,ceil,floor
from cmath import exp,pi
def e(x):return exp(2j*pi*x)
count=0
for N in (67,93,117,150):
    Q=int(sqrt(N));delta=1/log(2*N)
    z=[(n*n+3*n)%11-4 for n in range(1,N+1)]
    for k in range(-N+1,N+1):
        x=abs(k)/(2*N)
        qs=[q for q in range(Q,2*Q) if round(q*x)>0 and abs(round(q*x)-q*x)<=delta]
        if qs:
            assert 2*Q*x>=1-delta-1e-12
            assert len(qs)<=2*Q*x*(1+2*delta/x)+1e-8
            count+=1
    for q in range(Q,2*Q):
        V=[sum(x*e(a*(i+1)/q) for i,x in enumerate(z)) for a in range(q)]
        P=[(q*sum(z[i%q::q])-sum(z))/N for i in range(N)]
        for k in [1,N//4,N//2,N]:
            exact=sum(v*e((n+1)*k/(2*N)) for n,v in enumerate(P))
            calc=sum(V[b]*sum(e(n*(k/(2*N)-b/q)) for n in range(1,N+1)) for b in range(1,q))/N
            assert abs(calc-exact)<1e-7
print(count,"nonempty grid frequencies plus incomplete-period DFT identities passed")
