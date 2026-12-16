"""Finite coefficient identities only; no validation of asymptotic inputs."""
from math import exp
tests=0
for N in range(2,100):
    f=[0]+[(11*j*j+3*j+7)%13-6 for j in range(1,2*N+1)]
    E=[0]
    for a in f[1:]: E.append(E[-1]+a)
    D=[0]+[sum(f[a]*f[m-a] for a in range(1,m)) for m in range(1,2*N+1)]
    tri=sum(D[:N+1])
    for j in range(1,N+1):
        assert sum((j-m)*D[m] for m in range(1,j+1))==sum(E[r]*E[j-1-r] for r in range(j))
    for H in {1,N,max(1,N//4),max(1,N//2)}:
        left=sum(exp(-m/N)*(1-abs(m-N)/H)*D[m] for m in range(max(1,N-H),N+1))
        right=sum(exp(-m/N)*(1-abs(m-N)/H)*D[m] for m in range(N+1,N+H+1))
        whole=sum(exp(-m/N)*(1-abs(m-N)/H)*D[m] for m in range(max(1,N-H),N+H+1))
        diff=sum(D[N-r]*(1-exp(r/N)*max(0,1-r/H)) for r in range(N))
        assert abs(tri-exp(1)*left-diff)<1e-8
        assert abs(left+right-whole)<1e-8
        assert abs(tri-exp(1)/2*(left-right)-diff-exp(1)/2*whole)<1e-8
        tests+=1
print("4949 exact Cramer identities;",tests,"half-tent sign, center and exponential tests passed")
