"""Small numerical sign/alias checks, not a proof of the asymptotic diagnostic."""
from cmath import exp,pi
from math import cos,sin
def e(t):return exp(2j*pi*t)
for N in [80,107,192]:
    x=range(1,N+1)
    U=[0.]+[max(0,1-36*(n/N-.5)**2)**4 for n in x]
    a=sum(v*v for v in U)
    hat=lambda z,k:sum(z[n]*e(n*k/(4*N)) for n in x)
    q=lambda z:sum(z[u]*z[v] for u in x for v in range(1,N-u+1))
    direct=sum(e(-k/4)*hat(U,k)**2 for k in range(4*N))
    assert abs(direct-4*N*a)<1e-7
    for phase in [pi/8,-pi/8]:
        j=int(.8*N);om=2*pi*j/(4*N)
        z=[0.]+[U[n]*cos(om*(n-N/2)+phase) for n in x]
        tri=q(z)
        dft=sum(hat(z,k)**2*sum(e(-k*r/(4*N)) for r in x)/(4*N) for k in range(4*N))
        assert abs(tri-dft)<1e-7
        assert abs(hat(z,j)-.5*(exp(-1j*phase)*e(j/8)*sum(U)+exp(1j*phase)*e(-j/8)*hat(U,2*j)))<1e-8
        theta=[0.]+[float(n>1 and all(n%p for p in range(2,n))) for n in x]
        add=lambda s:[t+s*v for t,v in zip(theta,z)]
        assert abs(q(add(1))+q(add(-1))-2*q(theta)-2*tri)<1e-7
    print("DFT, alias, phase and quadratic identities passed at N",N)
for N in [500,1000,2000,4000]:
    U=[max(0,1-36*(n/N-.5)**2)**4 for n in range(N+1)]
    om=2*pi*int(N**.6)/(4*N)
    for phase in [pi/8,-pi/8]:
        z=[U[n]*cos(om*(n-N/2)+phase) for n in range(N+1)]
        partial=[0.]
        for v in z[1:]:partial.append(partial[-1]+v)
        q=sum(z[u]*partial[N-u] for u in range(1,N+1))
        model=.5*sum(v*v for v in U)*sin(2*phase)/om
        assert q*model>0
        print("smooth main sign, N, ratio",round(phase,3),N,round(q/model,4))
