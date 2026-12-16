from base import *
def projection(d):
 p=0.; e=0.
 for k,x in enumerate(d):
  if not k:continue
  t=np.zeros_like(x)
  for g in range(1,k+1):
   z=d[k-g].reshape(-1,2,2**(g-1)).sum(axis=2)
   t+=(z[:,0]-z[:,1])/2**g
  w=1-2**(-k)
  p+=t@t/w
  e+=w*(x@x)
 return p,e
print('log2N,M,E/M,p/M,F3/M,F4/M')
for j in range(12,24):
 N=2**j;b=real(N);M=len(b);m=N//ceil(log(2*N)**2)
 m-=(m%2==0)
 P=1<<(2*M-1).bit_length();i=(P+1-m)//2
 y=np.zeros(P);y[i:i+M]=b
 a=[];c=[]
 while len(y)>1:
  x=y[::2]-y[1::2];y=y[::2]+y[1::2]
  a.append((x-x[::-1])/2);c.append((x+x[::-1])/2)
 pa,ea=projection(a);pc,ec=projection(c)
 A=sum(x@x for x in a);C=sum(x@x for x in c)
 print(j,M,(A+C)/M,(pa+pc)/M,2*np.sqrt(A*C)/M,(np.sqrt(ea*pc)+np.sqrt(ec*pa))/M,sep=',')
