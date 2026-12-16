from cmath import exp
from math import log, pi
from random import Random
from functools import lru_cache

P=998244353
I2=(P+1)//2
def direct(f,N):
    return sum(f[a]*f[b] for a in range(1,min(N,len(f)))
               for b in range(1,min(N-a+1,len(f))))
@lru_cache(maxsize=None)
def torus(M,N):
    z=pow(3,(P-1)//M,P)
    assert (P-1)%M==0 and pow(z,M//2,P)==P-1
    out=[]
    u=1
    for j in range(1,M):
        u=u*z%P
        out.append((u,pow(u,(-N)%M,P)*pow((1-u)%P,P-2,P)%P))
    return out
def polynomial(f,u):
    r=0
    for v in reversed(f):
        r=(r*u+v)%P
    return r
def pv_mod(f,N,M):
    vals=[w*polynomial(f,u)**2%P for u,w in torus(M,N)]
    paired=(2*sum(vals[j-1]+vals[M-j-1] for j in range(1,M//2))*I2
            + vals[M//2-1])%P
    assert paired==sum(vals)%P
    c0=sum(f)**2
    c1=2*sum(i*a for i,a in enumerate(f))*sum(f)
    im=pow(M,P-2,P)
    return (sum(vals)*im+I2*c0+((N+I2)*c0-c1)*im)%P
def extension(f,N,rng):
    g=f[:]
    for i in range(N+1,2*N+1):
        g.append(rng.randint(-7,7))
    return g
def lambda_minus_one(n):
    f=[0.]+[-1.]*n
    for p in range(2,n+1):
        if any(p%d==0 for d in range(2,int(p**.5)+1)):
            continue
        q=p
        while q<=n:
            f[q]+=log(p)
            q*=p
    return f
def pv_float(f,N,M):
    terms=[]
    for j in range(1,M):
        z=exp(2j*pi*j/M)
        v=0j
        for a in reversed(f):
            v=v*z+a
        terms.append(v*v*exp(-2j*pi*j*N/M)/(1-z))
    c0=sum(f)**2
    c1=2*sum(i*a for i,a in enumerate(f))*sum(f)
    return sum(terms)/M+c0/2+((N+.5)*c0-c1)/M

def haar(h,d):
    return 1 if 0<=d<h else -1 if h<=d<2*h else 0
def haar_square(h,s):
    return sum(haar(h,d)*haar(h,s-d) for d in range(2*h))
def tent_coeff(H,s):
    return sum(v*(s-k+1) for k,v in enumerate((22,-36,18,-4)) if s>=k)*2*H - sum(
        v*(s-2*H*k+1) for k,v in enumerate((22,-36,18,-4)) if s>=2*H*k)
def theta(x):
    x=abs(x)
    if x<=.55: return 1.0
    if x>=.95: return 0.0
    u=(x-.55)/.4
    return 1-u*u*(3-2*u)
def main():
    rng=Random(20261212)
    mod_count=0; boundary_count=0
    for N in range(2,102):
        M=1
        while M<=4*N: M*=2
        for f in ([0]+[rng.randint(-11,11) for _ in range(N)], [0]*(N+1)):
            if not any(f):
                # Put mass precisely at a+b=N, as well as above it.
                a=N//2; b=N-a
                f[a]=7; f[b]=11
                f[N]=17
                boundary_count+=1
            v=direct(f,N)
            assert pv_mod(f,N,M)==v%P,(N,'modular PV does not match')
            g=extension(f,N,rng)
            assert direct(g,N)==v
            assert pv_mod(g,N,M)==v%P,(N,'extended PV does not match')
            mod_count+=2
    real_count=0; maxrel=0.0; maximag=0.0
    for N in (2,3,7,8,15,16,31,40,63,64,95,100,127,191,251):
        M=1
        while M<=4*N: M*=2
        f=lambda_minus_one(2*N)
        val=pv_float(f,N,M)
        err=abs(val.real-direct(f,N)); imag=abs(val.imag)
        scale=1+sum(map(abs,f))**2
        assert max(err,imag)<2e-10*scale, (N,err,imag)
        maxrel=max(maxrel,err/scale); maximag=max(maximag,imag/scale)
        real_count+=1
    integer_kernel_count=0
    for H in (1,2,4,8,16,32,64):
        hs=[2**j for j in range(H.bit_length())]
        for s in range(-3,6*H+3):
            direct_scaled=sum((2*H//h)*(11*haar_square(h,s)+8*haar_square(h,s-h)
                                 +2*haar_square(h,s-2*h)) for h in hs)
            assert direct_scaled==tent_coeff(H,s),(H,s)
            integer_kernel_count+=1
    partition_count=0
    for j0 in range(0,9):
        for j1 in range(j0,12):
            for u in (.55,.70,.95,1.1,1.5,1.9,2.0,*[rng.random()*2 for _ in range(30)]):
                x=u*(2**rng.randrange(j0,j1+1))
                s=sum(theta(x/(2**j))-theta(2*x/(2**j)) for j in range(j0,j1+1))
                assert abs(s-(theta(x/(2**j1))-theta(2*x/(2**j0))))<5e-15
                partition_count+=1
    print('PASS exact modular coefficient/PV tests:',mod_count)
    print('PASS explicit boundary stress vectors:', boundary_count)
    print('PASS true von Mangoldt tests (including prime powers, floating point):',real_count)
    print('Maximum scaled real/imaginary error: %.3g / %.3g' % (maxrel,maximag))
    print('PASS exact integer dyadic kernel checks:',integer_kernel_count)
    print('PASS dyadic frequency partition and transition checks:',partition_count)
    print('Scope: finite bookkeeping and identities, not a zero-ordinate bound or a proof of the target.')
if __name__=='__main__':
    main()
