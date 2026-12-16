from zeros import save,data
import numpy as np,csv,math
A=2**20
f=np.full(4*A+1,-1.);f[0]=0
comp=np.zeros(len(f),dtype=bool)
for p in range(2,len(f)):
 if comp[p]:continue
 comp[2*p::p]=True
 q=p
 while q<len(f):f[q]+=math.log(p);q*=p
F=np.r_[0.,np.cumsum(f)]
out=[]
with open(data/'prime_scales.csv') as fcsv:
 for row in csv.DictReader(fcsv):
  j=int(row['j']);X=2**j;h=int(row['h']);n=int(row['peak_n'])
  b=F[1:4*X+2].copy();b[h:]-=F[1:4*X+2-h]
  v=b@b/(2*X*h)
  # At center m, d_h(m)=sum B(i) B(m+h-1-i)/(2 X h)
  # Direct evaluation using fft autocorrelation across all m is unnecessary.
  del b
  out.append((j,h,n,v))
z=np.fft.irfft(np.fft.rfft(f[:3*A+1],8*A)**2,8*A)
S=np.r_[0.,np.cumsum(z)]
det=[]
for row,(j,h,n,v) in zip(csv.DictReader(open(data/'prime_scales.csv')),out):
 X=2**j; lo=n-2*h+2;hi=n+2*h
 # local double prefix, sum of triangularly weighted convolution
 t=np.r_[0.,np.cumsum(S[lo:hi+1]-S[lo])]
 d=(t[2*h:]-2*t[h:-h]+t[:-2*h])/(2*h*X)
 l=d[:h][::-1];r=d[h:]
 g=np.mean(l-r)/2
 assert abs(g-float(row['at_peak']))<1e-7,(j,h,g,row)
 det.append(dict(j=j,h=h,n=n,middle=row['middle'],V=v,pre_mirror=np.mean(abs(l)+abs(r))/2,post_mirror=np.mean(abs(l-r))/2,signed=g))
save('peak_breakdown',det)
for j in (12,14,16,18,19,20):
 for flag in (0,1):
  d=[r for r in det if r['j']==j and int(r['middle'])>=flag]
  print(j,flag,len(d),[round(sum(abs(r[k]) for r in d),6) for k in ('V','pre_mirror','post_mirror','signed')],sum(r['signed'] for r in d))
