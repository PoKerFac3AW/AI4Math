import csv,math
from pathlib import Path
import numpy as np
p=Path("data")
def save(name,r):
 with open(p/(name+'.csv'),'w',newline='') as file:
  w=csv.DictWriter(file,fieldnames=r[0]);w.writeheader();w.writerows(r)
def area(f,m,H):
 # f[0] is zero, support truncated beyond m+2H. Keep both outer tails for the recursive formula.
 lo=m-4*H; hi=4*H
 a=np.arange(lo,hi+1)
 x=f[np.maximum(0,a)]; y=f[np.maximum(0,m-a)]
 expected=float(np.dot(f[1:m+1],np.cumsum(f[:m])[::-1]))
 diag=(x@y)/2
 def sym(x,y):return (np.cumsum(x)-x*.5)@y
 q=sym(x,y);err=abs(q+diag-expected);h=1;data=[]
 while h<H:
  # make the first and last global indices even
  if lo%2:
   x=np.r_[0.,x];y=np.r_[0.,y];lo-=1
  if len(x)%2==0:x=np.r_[x,0.];y=np.r_[y,0.]
  def calc(v):
   l=np.r_[0.,v[1::2]];r=np.r_[v[1::2],0.];c=v[::2]
   return l-r,4*c+l+r,c+(l+r)*.5
  a,b,x=calc(x);c,d,y=calc(y)
  det=(a*d-c*b)/16
  nq=sym(x,y)
  err=max(err,abs(q-nq-det.sum()))
  data.append((h,float(det.sum()),float(abs(det).sum())))
  lo//=2;q=nq;h*=2
 err=max(err,abs(expected-q-diag-sum(v for _,v,_ in data)))
 assert err<1e-6*H
 return data,expected,diag,q,err
def prime():
 X=2**20;f=np.full(4*X+1,-1.);f[0]=0;comp=np.zeros(len(f),bool)
 for n in range(2,len(f)):
  if comp[n]:continue
  comp[2*n::n]=True;q=n
  while q<len(f):f[q]+=math.log(n);q*=n
 rows=[];detail=[]
 for r in csv.DictReader(open(p/'prime_summary.csv')):
  j=int(r['j']);X=2**j;L=math.log(2*X)
  for sample,n in [('peak',int(r['peak_n'])),('middle_peak',int(r['mid_n'])),('left',X),('center',X+X//2)]:
   dat,s,d,q,e=area(f,n,X)
   if sample=='peak':assert abs(abs(s/X)-float(r['max_abs_S_over_X']))<1e-6
   for h,v,w in dat:
    detail.append(dict(j=j,sample=sample,n=n,h=h,middle=int(L**2<h<X*math.exp(-L**(2/3))),signed=v/X,mass=w/X))
   for zone in ['all','middle']:
    sel=[(v/X,w/X) for h,v,w in dat if zone=='all' or L**2<h<X*math.exp(-L**(2/3))]
    if not sel: continue
    u=sum(w for v,w in sel);a=sum(abs(v) for v,w in sel);b=sum(v for v,w in sel)
    rows.append(dict(j=j,sample=sample,n=n,zone=zone,scales=len(sel),S_X=s/X,diag_X=d/X,root_X=q/X,mass=u,after_local=a,signed=b,local_ratio=a/u if u else 0,across_ratio=abs(b)/a if a else 0,error_X=e/X))
 save('area_by_scale',detail);save('area_summary',rows)
 for r in rows:
  if r['sample']=='peak' and r['j']>=16:print(*[round(float(r[k]),6) if k!='zone' else r[k] for k in ('j','zone','mass','after_local','signed','local_ratio','across_ratio','error_X')])
def phase():
 z=np.load(p/'zeros_T100000.npy');rows=[];summary=[]
 for t in range(6,16):
  T=2**t;g=z[(z>T)&(z<=2*T)];n=len(g)
  # all positive gaps <1 counted once
  gaps=[]
  for r in range(1,n):
   v=g[r:]-g[:-r];v=v[v<1]
   if not len(v):break
   gaps.append(v)
  gap=np.concatenate(gaps) if gaps else np.empty(0)
  d=math.ceil(math.log2(math.log(2*T)))
  for j in range(t, min(48,int((math.log(T)**1.5)/math.log(2)))+1):
   if math.log(T)<=((j+1)*math.log(2))**(2/3):continue
   for case in ['zeta','aligned']:
    omega=j*math.log(2) if case=='zeta' else 0.
    weights=2*np.cos(omega*gap)
    def E(a):return 1+np.maximum(0.,1-gap/a)@weights/n
    start=E(2.**(-d));prev=start;pos=0.;prod=1.;err=0.
    for h in range(-d,0):
     a=2.**h;now=E(2*a)
     # Independent integral of cross term from adjacent windows via event sweep
     u=np.unique(np.r_[g,g-a,g-2*a])
     y=(u[:-1]+u[1:])/2
     F=np.r_[0j,np.exp(1j*omega*g).cumsum()]
     lo,mi,hi=[F[np.searchsorted(g,y+c)] for c in [0,a,2*a]]
     cross=np.sum(np.diff(u)*((mi-lo)*np.conj(hi-mi)).real)/(n*a)
     rho=cross/prev;err=max(err,abs(now-prev-cross));prod*=1+rho;pos+=max(0.,rho)
     rows.append(dict(j=j,t=t,case=case,zeros=n,a=a,energy=prev,next_energy=now,cross=cross,rho=rho))
     prev=now
    err=max(err,abs(start*prod-prev));assert err<2e-6,err
    summary.append(dict(j=j,t=t,case=case,n=n,alpha=j/(t+1),steps=d,start=start,end=prev,product=prod,sum_positive=pos,error=err))
 save('phase_steps',rows);save('phase_summary',summary)
 for r in summary:
  if r['j']==20 and r['t'] in (9,10,12,14,15):print(r['t'],r['case'],*[round(float(r[k]),5) for k in ('start','end','sum_positive','error')])
if __name__=='__main__':prime();phase()
