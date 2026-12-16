"""Finite double-precision diagnostic only. Not part of the proof. Python 3.10+ stdlib."""
from math import log, isqrt
from array import array
from collections import Counter
def trial(N):
    U=log(N)
    X=1
    while 4*X*(1+U)**2<=N: X*=2
    assert 2*X*(1+U)**2<=N<=4*X*(1+U)**2 and N<=X*X
    prime=bytearray([1])*(N+1)
    prime[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if prime[p]: prime[p*p::p]=bytes((N-p*p)//p+1)
    # Prefix of 1_prime - 1/log a. All sampled intervals lie strictly above X.
    F=array('d',[0.])*(N+1)
    L=array('d',[0.])*(N+1)
    for i in range(2,N+1):
        L[i]=log(i)
        F[i]=F[i-1]+prime[i]-1/L[i]
    for k in range(X.bit_length()-1):
        h=2**k
        if h<=U*U: continue
        D=array('d',[0.])*(N+1)
        P=array('d',[0.])*(N+1)
        for i in range(2*X+1,N-2*X):
            d=F[i]-2*F[i-h]+F[i-2*h]
            D[i]=d
            if (U*d)**2>h: P[i]=L[i]*d
        for M in [N,N-h,N-2*h]:
            pp,nn,mix=Counter(),Counter(),Counter()
            for i in range(2*X+1,M-2*X):
                j=M-i
                a,b=P[i],P[j]
                if not (h<U*abs(D[i]*D[j]) and abs(a)<U*abs(b) and abs(b)<U*abs(a)): continue
                t=int(abs(a*b)/(h*U))
                if not t: continue
                (mix if a*b<0 else pp if a>0 else nn)[t]+=1
            pos=pp+nn
            keys=set(pos)|set(mix)
            cnt=sum(pos.values())+sum(mix.values())
            match=2*sum(min(pos[t],mix[t]) for t in keys)
            mass=sum(t*(pos[t]+mix[t]) for t in keys)
            unmatched=sum(t*abs(pos[t]-mix[t]) for t in keys)
            score=sum(t*(pos[t]-mix[t]) for t in keys)
            print(N,X,h,N-M,sum(pp.values()),sum(nn.values()),sum(mix.values()),cnt,match,mass,unmatched,score,sep=',')
if __name__=='__main__':
    print('N,X,h,N_minus_M,pp,nn,mixed,nonzero_rows,paired_rows,mass,unmatched_mass,signed_score')
    for n in [262144,524288,1048576,1048577]:
        trial(n)
