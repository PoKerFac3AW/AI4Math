# Direct small-grid check. No shared FFT identity used in the triangle.
import math
for X in [512,2048,8192]:
 L=math.log(2*X)
 D=2**int(math.log2(X/L**2))
 f=[0.]+[-1.]*(2*X)
 for p in range(2,2*X+1):
    if all(p%i for i in range(2,math.isqrt(p)+1)):
        q=p
        while q<=2*X:
            f[q]+=math.log(p)
            q*=p
 F=[0.]
 for v in f[1:]: F.append(F[-1]+v)
 def score(r):
    return F[r]**2+sum(F[s]**2/(r-s+1) for s in range(1,r+1))/math.log(4*D)
 good=sorted(range(D,2*D),key=score)[:(D+1)//2]
 R=good[0];err=0;mx=0;allmx=0
 for N in range(X,2*X+1):
    c=0
    for a in range(1,2*D):
        c+=f[a]*F[N-a]
        if a>=D:allmx=max(allmx,abs(c))
        if a==R:
            removed=2*c-F[R]**2
            mx=max(mx,abs(removed))
    full=sum(f[a]*F[N-a] for a in range(1,N))
    inside=sum(f[a]*(F[N-a]-F[R]) for a in range(R+1,N-R))
    err=max(err,abs(full-inside-removed))
 print('X D R',X,D,R,'max_removed/X',mx/X,'max_corner_all_R/X',allmx/X,'max_error/X',err/X)
 assert err<1e-8*X
