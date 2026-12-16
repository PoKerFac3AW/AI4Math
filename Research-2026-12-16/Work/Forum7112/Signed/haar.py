from base import *
def haar(b,m):
    if m%2==0:m-=1
    n=1
    while n<2*len(b):n*=2
    a=(n+1-m)//2
    y=np.zeros(n,dtype=np.int64)
    y[a:a+len(b)]=b
    p=np.pad(b,(0,len(b)))[:m-1];direct=np.dot(p,p.cumsum()[::-1])
    ds=[]
    while len(y)>1:
        ds.append(y[::2]-y[1::2])
        y=y[::2]+y[1::2]
    assert y[0]==0
    diag=0; v=[0 for _ in ds]
    for k,d in enumerate(ds):
        diag-=int(np.dot(d,d[::-1]))*(n//2**(k+1))
        for g in range(1,len(ds)-k):
            x=d[::-1].reshape(-1,2,2**(g-1)).sum(axis=2)
            v[g]+=int(np.dot(ds[k+g],x[:,0]-x[:,1]))*(n//2**g)
    assert int(direct)*2*n==diag+sum(v)
    return m,direct,diag/(2*n),np.array(v)/(2*n)
with open('haar.csv','w',newline='') as f:
    row=csv.writer(f).writerow
    row(['j','M','m_odd','triangle/M','equal/M','gap1/M','gap2/M','gap3/M','gap4plus/M','abs_sum_gaps/M'])
    for j in range(12,24):
        Y=2**j
        b=real(Y)
        m,t,d,v=haar(b,Y//ceil(log(2*Y)**2))
        row([j,len(b),m,*[z/len(b) for z in (t,d,*v[1:4],sum(v[4:]),sum(abs(v)))]])

from itertools import combinations_with_replacement
count=0
for M in range(2,9):
    for positions in combinations_with_replacement(range(M),M):
        b=np.bincount(positions,minlength=M)-1
        for m in range(1,2*M,2):
            haar(b,m)
            count+=1
print(count)

