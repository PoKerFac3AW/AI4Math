from base import *
def path(j,paired):
    M=2**j
    rng=np.random.default_rng(7112+j)
    a=np.zeros(M)
    for k in range(max(4,(j+3)//4),j//2+1,2):
        h=2**k
        if 2*h>2**(j//2):break
        signs=rng.choice([-1.,1.],size=M//(2*h))
        short=rng.choice([-1.,1.],size=2*len(signs))
        if paired:short[1::2]=signs[::-1]
        for d,z in [(2*h,signs),(h,short)]:
            t=a.reshape(-1,d)
            t[:,:d//2]+=z[:,None]/np.sqrt(d)
            t[:,d//2:]-=z[:,None]/np.sqrt(d)
    s=a.cumsum()
    s[abs(s-np.rint(s))<1.e-8]=np.rint(s[abs(s-np.rint(s))<1.e-8])
    b=np.diff(np.r_[0,np.floor(s).astype(np.int64)])
    assert b.min()>=-1 and b.max()<=1 and b.sum()==0
    return b
def measure(b):
    M=len(b)
    F=np.fft.rfft(b,2*M)
    r=np.rint(np.fft.irfft(F*F.conj(),2*M)[:M]).astype(np.int64)
    q=(log(2)*r[0]-2*np.dot(r[1:],np.log(np.arange(1,M))))/(2*M)
    t=np.rint(np.fft.irfft(F**2,2*M)).astype(np.int64).cumsum()
    assert t[-1]==0
    return M,q,r[0]/M,t[M-1]/M,abs(t).max()/M
with open('separation.csv','w',newline='') as f:
    row=csv.writer(f).writerow
    row(['sample','j','M','log(A/B)/M','D/M','T(M+1)/M','max_abs_T/M'])
    for j in range(12,24):
        row(['prime Y=2^j',j,*measure(real(2**j))])
    for j in range(12,22,2):
        for paired in [False,True]:
            row(['paired' if paired else 'independent',j,*measure(path(j,paired))])
