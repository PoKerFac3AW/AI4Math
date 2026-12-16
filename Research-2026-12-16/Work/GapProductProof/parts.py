from math import log, log1p, ceil
import csv
def ranks(n):
    a=bytearray(3*n+1)
    theta=0
    x=[]
    for p in range(2,len(a)):
        if a[p]:continue
        for t in range(2*p,len(a),p):a[t]=1
        theta+=log(p)
        x.extend([p]*(int(theta)-len(x)))
        if len(x)>=n:return x[:n]
with open('parts.csv','w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['X','H','K','short','middle','long','middle_compressed','middle_stretched'])
    for j in range(8,14):
        n=2**j; x=ranks(n); L=log(n); h=ceil(L**2); K=int(n/L**2)
        parts=[0.]*5
        for k in range(1,n):
            s=log1p(1/k)
            ix=0 if k<=h else 1 if k<=K else 2
            for i in range(n-k):
                d=x[i+k]-x[i]
                z=log(k/(d or .25))+(d-k)*s
                parts[ix]+=z
                if ix==1 and d!=k:parts[3+(d>k)]+=z
        out.writerow([n,h,K]+[round(z/(n*L**2),7) for z in parts])
