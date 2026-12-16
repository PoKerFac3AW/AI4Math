# Exact integer audit. Level h stores h times its triangular averages.
from math import log,ceil
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(k,a):return (k*a[0],k*a[1])
def sym(z):
    ans=q=0
    for i in sorted(z):
        x,y=z[i]
        ans+=(2*q+x)*y
        q+=x
    return ans
for X in [4096,32768,262144]:
    b=ceil(log(X));D=b*b;K=(2*X-1)//D
    H=1<<(K-1).bit_length()
    p=bytearray([1])*(8*K*D+1);p[0:2]=bytes(2)
    for i in range(2,int(len(p)**.5)+1):
        if p[i]:p[i::i]=bytes((len(p)-1)//i)
    c=[0];pi=0;baseline=0.;prev=0
    for i in range(2,len(p)):
        pi+=p[i];baseline+=1/log(i)
        if i%D==0:
            new=pi//b-int(baseline/b);c.append(new-prev);prev=new
    for m in [X//D,(3*X//2)//D,K]:
        z={i:(c[i] if i>0 else 0,c[m-i] if i<m else 0) for i in range(m-8*K,8*K+1)}
        diag=sum(x*y for x,y in z.values())
        start=sym(z)
        h=1; total=mass=0
        while h<H:
            old=sym(z);w={};step=variation=0
            for j in range(min(z)//2,(max(z)+1)//2+1):
                a,v,bv=[z.get(2*j+t,(0,0)) for t in (-1,0,1)]
                w[j]=add(add(a,bv),mul(2,v))
                loc=det(add(a,mul(-1,bv)),add(mul(4,v),add(a,bv)))
                step+=loc;variation+=abs(loc)
            assert 8*old-2*sym(w)==step
            total+=step*(H//h)**2;mass+=variation*(H//h)**2
            z=w;h*=2
        tri=sum(c[a]*sum(c[1:m-a+1]) for a in range(1,m+1))
        assert 16*H*H*tri==8*H*H*diag+8*sym(z)+total
        print('X m triangle diag/2 root signedArea absoluteArea',X,m,tri,diag/2,sym(z)/(2*H*H),total/(16*H*H),mass/(16*H*H))
