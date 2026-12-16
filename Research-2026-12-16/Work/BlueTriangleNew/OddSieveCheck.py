"""Exact checks of the three-endpoint coprimality identity and prime-data test."""
from math import gcd,log,prod
from collections import defaultdict
from functools import lru_cache
@lru_cache(None)
def primes(n):
    ans=[]
    for p in range(2,n+1):
        if all(p%q for q in ans if q*q<=p): ans.append(p)
    return ans
@lru_cache(None)
def factors(n):
    return frozenset(p for p in primes(abs(n)) if p>=5 and n%p==0)
def compute(X,f,exact):
    F=[0]
    for x in f[1:]: F.append(F[-1]+x)
    res=[0.,0.,0.,0.]
    count=0
    for h in [1<<k for k in range(X.bit_length()-1)]:
        def B(i): return F[max(i,0)]-F[max(i-h,0)]
        for n in ([X,X+1,2*X-1] if exact else [X+X//3]):
            for k in range(h):
                a=n-k+h-1
                b=n+k+h
                vals=[(i,B(i)*(B(a-i)-B(b-i))) for i in range(1,b) if B(i)*(B(a-i)-B(b-i))]
                w=sum(t for i,t in vals)
                assert abs(w-sum(B(i)*B(a-i) for i in range(1,a))+sum(B(i)*B(b-i) for i in range(1,b)))<1e-7
                coeff=defaultdict(int)
                for i,t in vals:
                    ds=[1]
                    for p in sorted(factors(i)|factors(a-i)|factors(b-i)):
                        ds+=[-p*d for d in ds]
                    for d in ds: coeff[d]+=t
                filt=sum((1 if d>0 else -1)*v*v for d,v in coeff.items())
                if exact:
                    def radical(i): return prod(factors(i)|factors(a-i)|factors(b-i))
                    z=[(radical(i),t) for i,t in vals]
                    assert filt==sum(t*u for i,t in z for j,u in z if gcd(i,j)==1)
                # primes larger than the largest nonzero endpoint cannot divide it
                density=prod(1-(len({0,a%p,b%p})/p)**2 for p in primes(b) if p>=5)
                scale=1/(4*h*(2*h*X)**2)
                res[0]+=w*w*scale
                res[1]+=filt/density*scale
                res[2]+=abs(filt/density-w*w)*scale
                res[3]+=int(filt<0)
                count+=1
    print(X,count,*[round(x,8) for x in res])
print('X samples Qodd signed_sieve abs_error negative_terms')
compute(32,[0]+[(i*i+7*i)%13-6 for i in range(1,97)],True)
for X in [64,128,256]:
    f=[0]+[-1.]*(3*X)
    for p in primes(3*X):
        t=p
        while t<=3*X:
            f[t]+=log(p)
            t*=p
    compute(X,f,False)

# Check the prime-power substitution and one admissible sparse deletion.
def endpoint_test(X):
    a=[0]+[-1.]*(3*X)
    b=a.copy()
    for p in primes(3*X):
        b[p]+=log(p)
        t=p
        while t<=3*X:
            a[t]+=log(p)
            t*=p
    def pref(f):
        z=[0.]
        for v in f[1:]:z.append(z[-1]+v)
        return z
    A,B=map(pref,[a,b])
    n=X+X//3
    total=0.
    for h in [1<<k for k in range(X.bit_length()-1)]:
        def window(F,i): return F[max(i,0)]-F[max(i-h,0)]
        for k in range(h):
            left=n-k+h-1
            right=n+k+h
            def weights(F):
                return [window(F,i)*(window(F,left-i)-window(F,right-i))/(2*h*X) for i in range(1,right)]
            w,v=weights(A),weights(B)
            # A small-data diagnostic: delete diagonal independently of asymptotic row budget.
            change=abs((sum(w)**2-sum(t*t for t in w))-(sum(v)**2-sum(t*t for t in v)))
            bound=sum(abs(x-y) for x,y in zip(w,v))*(sum(map(abs,w))+sum(map(abs,v)))
            assert change<=bound+1e-10
            total+=change/(4*h)
    print('prime-power check',X,'diagonal-removed absolute change',round(total,8))
for X in [64,128,256]:endpoint_test(X)
