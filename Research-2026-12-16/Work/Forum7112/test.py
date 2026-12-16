import numpy as np, csv
from math import log,ceil
def test(c):
    M=len(c)
    b=c-1
    B=np.fft.rfft(b,2*M)
    r=np.rint(np.fft.irfft(B*B.conj(),2*M)[:M]).astype(np.int64)
    e=log(2)*r[0]-2*np.dot(r[1:],np.log(np.arange(1,M)))
    s=np.cumsum(b)
    assert s[-1]==0 and min(c)>=0
    h=1; dy=0
    while h<=M:
        dy+=np.sum((np.pad(s,(h,0))-np.pad(s,(0,h)))**2)/h
        h*=2
    if M<=1500:
        u=np.cumsum(np.log(np.arange(1,M+1)))
        U=np.r_[0,u[:-1]]
        v=sum(c*(U+U[::-1]))+log(2)*r[0]/2
        for k in range(1,M):v-=log(k)*(M-k+np.dot(c[k:],c[:-k]))
        assert abs(2*v-e)<1e-5
    return M,r[0]/M,e/(2*M),dy/M,max(abs(s))
def real(Y):
    H=ceil(log(2*Y)**2)
    M=ceil(2*Y/H)
    a=np.ones(2*Y+1,dtype=bool);a[:2]=False
    v=np.full(M*H,-1.);v[2*Y:]=0.
    for p in range(2,int((2*Y)**.5)+1):
        if a[p]:
            a[p*p::p]=False
            q=p*p
            while q<=2*Y:v[q-1]+=log(p);q*=p
    p=np.flatnonzero(a)
    v[p-1]+=np.log(p)
    for k in range(1,65):
        i=np.arange(k,Y,64,dtype=float)
        t=i/Y
        v[Y+k-1:2*Y-1:64]*=1/(1+np.exp(np.clip(1/(1-t)-1/t,-700,700)))
    v[2*Y-1]=0
    b=v.reshape(M,H).mean(axis=1)
    s=np.cumsum((b-b.mean())/(1+b.mean()))
    s[-1]=0
    return test(1+np.diff(np.r_[0,np.floor(s).astype(np.int64)]))
def mock(j):
    M=2**j
    i=np.arange(M+1)
    s=np.zeros(M+1)
    for k in range(5,j//2+1):
        s+=2**(k/2)*np.sin(2*np.pi*(i%(2**k))/(2**k)) / 5
    return test(1+np.diff(np.floor(s).astype(np.int64)))
with open('values.csv','w',newline='') as f:
    row=csv.writer(f).writerow
    row(['kind','j','M','D/M','log(A/B)/M','dyadic/M','max_discrepancy'])
    for j in range(10,24):row(['Y=2^j',j,*real(2**j)])
    for j in range(12,22):row(['synthetic M=2^j',j,*mock(j)])
