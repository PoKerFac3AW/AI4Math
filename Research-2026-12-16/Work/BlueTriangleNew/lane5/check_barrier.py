"""Finite integer checks for the discrete obstruction, not a proof of the infinite theorem."""
def tri(z, n):
    p=[0]
    for a in range(1,n+1):
        p.append(p[-1]+z[a])
    return sum(z[a]*p[n-a] for a in range(1,n+1))

def pair(k,R):
    return (1 if k<=R else -1,1 if R//2<k<=3*R//2 else -1)

for R in [2,4,8,16,32,64,128,1024,4096]:
    A=B=P=0
    for k in range(1,2*R+1):
        u,v=pair(k,R)
        A+=u
        B+=v
        assert A==min(k,2*R-k)
        P+=v*A
    assert A==B==0 and 2*P==R*R

# A small exact instance of the pulse identity (not the large asymptotic parameters).
for N in (512,1024,2048,4096):
    z=[0]*(N+1)
    L=N//16
    predicted=0
    for j,(H,R) in enumerate(((4,2),(16,4))):
        s=H//R
        assert L%(2*H)==0
        for i in range(L//(2*H)):
            for k in range(1,2*R+1):
                n=N//4+j*L+2*H*i+s*k
                z[n],z[N-n]=pair(k,R)
        predicted+=L//(2*H)*R*R
    assert sum(z)==0 and tri(z,N)==predicted
    Y=2*N-2
    w=[0]+[(1+2*z[(i+1)//2]) if i%2 else -1 for i in range(1,Y+1)]
    assert set(w[1:]) <= {-1,1,3}
    assert tri(w,Y)==4*predicted+N-1
    print('toy N, T_z, T_w:',N,predicted,tri(w,Y))
for m in (16,64,256,1024):
    N=2**(8*m); L=N//(16*m); predicted=0
    for j in range(m,2*m):
        H=4**j
        R=(1<<(3*((m.bit_length()-1)//2)))*2**j
        assert H%R==L%(2*H)==R%2==0
        predicted+=L//(2*H)*R*R
    assert 32*predicted==N*m**3
    print('exact compressed check: m =',m)
print('all finite checks passed')

