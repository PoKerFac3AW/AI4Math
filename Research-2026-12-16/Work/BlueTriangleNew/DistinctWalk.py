# Small exact signed relation audit. Integer DP versus Fourier/Newton.
import math, cmath, random
from collections import defaultdict
rng=random.Random(20261213)
X=128
M=8*X
L=math.log(2*X)
p=math.ceil(math.log(M))
m=math.ceil(L**3)
f=[0.]+[-1.]*(2*X-1)
for a in range(2,2*X):
    if all(a%i for i in range(2,math.isqrt(a)+1)):
        j=a
        while j<2*X:
            f[j]+=math.log(a)
            j*=a
F=[0.]
for v in f[1:]: F.append(F[-1]+v)
G=[F[j]*min(1.,(2*X-j)/X) for j in range(2*X)]+[0.]
g=[0.]+[G[j]-G[j-1] for j in range(1,2*X+1)]
roots=[cmath.exp(2j*math.pi*k/M) for k in range(M)]
def dft(a,k):
    return sum(v*roots[(-k*j)%M] for j,v in enumerate(a))
c=[dft(g,k)**2*dft([1.]*(X+1),k)/M for k in range(M)]
# centered tent of radius X/2 shifted to X/2
h=X//2
ker=[abs(dft([1.]*h,k))**2*roots[(-h*k)%M]/(M*h) for k in range(M)]
w=[sum(ker[(k-j)%M]*c[j] for j in range(M)) for k in range(M)]
weights=[abs(v) for t in w for v in (t.real,t.imag)]
W=sum(weights)
atoms=[]
for a in rng.choices(range(2*M),weights=weights,k=m):
    k,r=divmod(a,2)
    b=r+(2 if (w[k].imag if r else w[k].real)<0 else 0)
    atoms.append((k,b))
d=2*p
# store signed difference directly in Z[i] via component array
dp=[[0]*(4*M) for _ in range(d+1)]
dp[0][0]=1
for j,(k,b) in enumerate(atoms):
    for r in range(min(j+1,d),0,-1):
        src=dp[r-1]; dest=dp[r]
        for index,count in enumerate(src):
            if count:
                pos,phase=divmod(index,4)
                dest[4*((pos+k)%M)+(phase+b)%4]+=count
                dest[4*((pos-k)%M)+(phase-b)%4]+=count
plus,_,minus,_=dp[d][:4]
Z=(plus-minus)/(2**d*math.comb(m,d))
avg=0.;peak=0.;taperErr=0.
for n in range(M):
    y=[roots[(k*n+b*(M//4))%M].real for k,b in atoms]
    s=[sum(v**r for v in y) for r in range(1,d+1)]
    e=[1.]
    for r in range(1,d+1):
        e.append(sum((-1)**(i-1)*s[i-1]*e[r-i] for i in range(1,r+1))/r)
    avg+=e[-1]/(M*math.comb(m,d));peak=max(peak,abs(s[0])/m)
    true=(1-abs(n-h)/h)*sum(f[j]*F[n-j] for j in range(1,n)) if n<=X else 0.
    taperErr=max(taperErr,abs(sum(w[k]*roots[(k*n)%M] for k in range(M))-true))
print('X M m d',X,M,m,d)
print('positive',plus,'negative',minus)
print('exact normalized',Z,'Newton',avg,'max sample mean',peak,'taper error',taperErr)
assert abs(Z-avg)<1e-7*max(1e-30,abs(Z)) and taperErr<1e-8
