"""Exact range of integer centers using a single linear FFT convolution."""
import numpy as np,math
from zeros import save,data
J=20;A=2**J
prime=np.ones(3*A+1,dtype=bool);prime[:2]=False
for p in range(2,math.isqrt(3*A)+1):
 if prime[p]:prime[p*p::p]=False
f=np.full(len(prime),-1.);f[0]=0
for p in np.flatnonzero(prime):
 k=int(p)
 while k<=3*A:
  f[k]+=math.log(p);k*=int(p)
F=np.cumsum(f);raw=np.fft.irfft(np.fft.rfft(f,8*A)**2,8*A)[:3*A+1];S=np.cumsum(raw)
summary=[];scales=[];tails=[];samples=[]
def pre(a):return np.r_[0.,a.cumsum()]
for j in range(10,J+1):
 X=2**j;L=math.log(2*X);sl=slice(X,2*X);s=S[sl]/X; worst=int(np.abs(s).argmax())
 tested=np.unique(np.r_[np.linspace(X,2*X-1,9,dtype=int),X+worst])
 check=max(abs(np.dot(f[1:n],F[n-1:0:-1])-S[n])/X for n in tested)
 sums=pre(S[:3*X+1]/X)
 def tent(h):
  # moving average of h backward averages starting at n,...,n+h-1
  a=pre((sums[X+1:2*X+h]-sums[X+1-h:2*X])/h)
  return (a[h:]-a[:-h])/h
 gabs=np.zeros(X);mid=np.zeros(X);midabs=np.zeros(X);gall=np.zeros(X)
 old=s.copy();vals=[];di=0
 for k in range(j):
  h=2**k;new=tent(2*h);g=old-new;old=new
  # independent point check d_h via convolution coefficients and tent weights
  n=X+worst
  w=np.convolve(1-np.abs(np.arange(-h+1,h))/h,np.r_[np.ones(h),-np.ones(h)]) if h<=256 else None
  if w is not None:di=max(di,abs(g[worst]-np.dot(raw[n-2*h+2:n+2*h],w)/(4*X*h)))
  M=L*L<h<X*np.exp(-L**(2/3))
  gall+=g;gabs+=abs(g)
  if M:mid+=g;midabs+=abs(g)
  vals.append(g[worst])
  scales.append(dict(j=j,h=h,T_match=X//h,middle=int(M),at_peak=g[worst],peak_n=n,max_abs=np.abs(g).max(),rms=np.sqrt(np.mean(g*g)),argmax=X+int(np.abs(g).argmax())))
 err=np.abs(s-old-gall).max()
 assert max(check,err,di)<1e-6,(j,check,err,di)
 a=np.abs(mid).argmax()
 summary.append(dict(j=j,X=X,peak_n=X+worst,max_abs_S_over_X=abs(s[worst]),peak_normalized=abs(s[worst])/L**2,max_gabs=gabs.max(),gabs_at_peak=gabs[worst],signed_at_peak=gall[worst],root_at_peak=old[worst],peak_fraction=abs(gall[worst])/gabs[worst],mid_layers=sum(r['middle'] for r in scales if r['j']==j),max_mid=abs(mid[a]),mid_n=X+int(a),mid_unsigned_here=midabs[a],max_mid_unsigned=midabs.max(),rms=np.sqrt(np.mean(s*s)),check_direct=check,check_kernel=di,check_rebuild=err))
 for v in tested:
  i=v-X;samples.append(dict(j=j,n=v,S_over_X=s[i],root=old[i],signed=gall[i],absolute=gabs[i],middle=mid[i]))
 np.savez_compressed(data/('centers_%d.npz'%j),S_over_X=s,root=old,absolute=gabs,middle=mid,mid_absolute=midabs)
save('prime_summary',summary);save('prime_scales',scales);save('prime_checks',samples)

