"""Finite diagnostics only. Run with NumPy and the supplied beurling_test directory."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'beurling_test'/'code'))
from bcommon import np, zeros, coef
rng=np.random.default_rng(1213)
pi=np.pi
T=1024
lam=36.
h=2*pi/lam
def M(t): return t*np.log(t/(2*pi*np.e))/(2*pi)
def dpp(m,n):
    z=np.arange(m)
    V=np.exp(2j*pi*np.outer(z,np.arange(n))/m)/np.sqrt(m)
    K=V@V.conj().T
    ids=[]
    for _ in range(n):
        p=np.maximum(K.diagonal().real,0)
        i=rng.choice(m,p=p/p.sum())
        ids.append(i)
        K-=np.outer(K[:,i],K[i,:])/p[i]
    assert len(set(ids))==n
    return np.sort(ids)
# One small block per half in this finite experiment
m=40
edges=np.arange(int(np.ceil(T/h)),int(2*T/h)+1,m)
counts=np.diff(np.floor(M(edges*h)+rng.random(len(edges))).astype(int))
blocks=[h*(i+dpp(m,n)) for i,n in zip(edges,counts)]
P=len(blocks)//2
a=rng.uniform(0,2*pi,P)
b=(3*pi/4-a)%(2*pi)
def shift(ang):
    return np.concatenate([v+t/lam for v,t in zip(blocks,ang)])
g=shift(np.column_stack((a,b)).ravel())
assert np.all(np.diff(g)>0)
def gain(a,b):
    total=0
    for i,(u,v) in enumerate(zip(a,b)):
        x=blocks[2*i][:,None]+u/lam
        y=blocks[2*i+1][None,:]+v/lam
        total+=4*np.sum((coef(x,y)*np.exp(1j*(lam+np.log(2))*(x+y))).real)
    return total
# Average over cyclic shifts of the second angle for independent control
control=np.mean([gain(a,(b+2*pi*j/16)%(2*pi)) for j in range(16)])
print('packets',P,'points',len(g),'cross beta mirror',gain(a,b),'control',control)
assert gain(a,b)>abs(control)
def test(z,tag):
    for name,X in [('A=1',z),('A=1.1',z**1.1),('A=2.5',z**2.5),('log^2 K=1',z*np.log(z)**2),('log^3',z*np.log(z)**3)]:
        x=np.unique(np.r_[X,np.nextafter(X,0.),np.geomspace(X[0],X[-1],3000)])
        mn=1.
        for xx in np.array_split(x,80):
            s=(np.cos(np.log(xx[:,None])*z)*(xx[:,None]>=X)).sum(axis=1)
            d=1-1/xx-2*s/np.sqrt(xx)
            mn=min(mn,d.min())
        print(tag,name,len(z),'min sampled density',round(mn,6))
test(g,'mirror-shell')
test(zeros(2048),'real-prefix')

