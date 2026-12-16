"""Run from this folder with Python 3 and numpy. All log functions are natural."""
from pathlib import Path
import numpy as np,csv,math
data=Path('data')
def save(name,rows):
 with (data/(name+'.csv')).open('w',newline='',encoding='utf-8') as fp:
  w=csv.DictWriter(fp,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
z=np.load(data/'zeros_T100000.npy')
assert np.all(np.diff(z)>0) and len(z)==138069
def pairs():
 # Compact triangular gap weights. Pair indices ordered; positive gaps doubled.
 rows=[]; summaries=[]
 for j in range(10,21):
  X=2**j;L=np.log(2*X); bs=ab=diag=near=0.
  for t in range(0,min(j,15)+1):
   T=2**t;u=z[(z>T)&(z<=2*T)];N=len(u)
   dd=[]
   for k in range(1,N):
    a=u[k:]-u[:-k];a=a[a<1]
    if not len(a):break
    dd.append(a)
   a=np.concatenate(dd) if dd else np.empty(0)
   idx=a>1/np.log(2*T); w=2*(1-a)/T
   v=w*np.cos(a*np.log(X))
   b=v[idx].sum(); p=w[idx].sum(); near0=v[~idx].sum()
   active=t*np.log(2)>L**(2/3)
   if active:bs+=b;ab+=p;diag+=N/T;near+=near0
   rows.append(dict(j=j,X=X,log2T=t,T=T,n_zeros=N,active=int(active),mid_pairs_ordered=2*int(idx.sum()),B_signed=b,B_mass=p,B_abs_cos=np.abs(v[idx]).sum(),near_signed=near0,diag=N/T,positive_kernel=b+near0+N/T))
   assert b+near0+N/T>-1e-8
  summaries.append(dict(j=j,Tmax=2**min(j,15),complete=int(j<=15),B=bs,mass=ab,ratio=bs/ab if ab else 0,B_over_L2=bs/L**2,diag=diag,near=near))
 save('gap_shells',rows);save('gap_summary',summaries)
 # Exact full Lorentzian statistic up to 32768 for j<=15 and 8192 for larger j, no gap truncation.
 rows=[]
 for j in range(10,21):
  total=0.;L=np.log(2**(j+1));xlog=j*np.log(2.)
  for t in range(min(j,15 if j<=15 else 13)+1):
   T=2**t;a=z[z<=T];n=len(a);s=float(n)
   for start in range(0,n,128):
    end=min(start+128,n)
    d=a[start:end,None]-a[None,:end]
    s+=2*np.tril(4*np.cos(d*xlog)/(4+d*d),start-1).sum()
   if t<=9:
    d=a[:,None]-a;assert abs(s-(4*np.cos(d*xlog)/(4+d*d)).sum())<1e-7
   total+=s/T
   rows.append(dict(j=j,log2T=t,T=T,n_zeros=n,F=s,F_per_T=s/T,ratio_to_diag=s/n if n else 0,partial_A_over_L2=total/L**2,complete_A=int(j==t)))
 save('montgomery',rows)
if __name__=='__main__':pairs()



