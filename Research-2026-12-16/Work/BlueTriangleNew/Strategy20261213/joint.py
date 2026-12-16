"""Test page 7 using every fully covered height shell. No extrapolation."""
from zeros import z,np,save
lookup={}
for t in range(16):
 T=2**t
 a=z[(z>T)&(z<=2*T)]
 gaps=[]
 for k in range(1,len(a)):
  d=a[k:]-a[:-k];d=d[d<1]
  if not len(d):break
  gaps.extend(d[d>1/np.log(2*T)])
 g=np.array(gaps)
 for i in range(t,23):
  lookup[i,t]=float(2*((1-g)*np.cos(i*np.log(2)*g)).sum()/T)
rows=[]
for j in range(10,21):
 L=(j+1)*np.log(2)
 for k in range(j):
  h=2**k
  best=max((lookup[i,t]/(L*2**(max(0,j-i)/2)*(4/3)**(abs(k+t-i)/2)),i,t) for i in range(j+3) for t in range(min(i,15)+1))
  rows.append(dict(j=j,k=k,h=h,middle=int(L*L<h<2**j*np.exp(-L**(2/3))),covered=int(j+2<=15),max_ratio=best[0],location_i=best[1],height_t=best[2],observed_hit=int(best[0]>1)))
save('joint_filter',rows)
for sub in (rows,[r for r in rows if r['covered']],[r for r in rows if r['middle']]):
 print(len(sub),max(sub,key=lambda r:r['max_ratio']))
