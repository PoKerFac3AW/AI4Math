"""Diagnostic of signed local lag, not a test of asymptotic H5 for zeta."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'beurling_test'/'code'))
from bcommon import np,zeros
c=1.5*np.pi
print("sinc prediction",np.sin(c)/c)
print("T grid lag/energy moving_error_rms/frozen_rms positive_energy_fraction")
for T in [512,2048,8192]:
    z=zeros(T*np.exp(.18))
    for n in [2048,4096]:
        u=np.arange(n)/n*.16
        s=np.log(T)+u
        w=np.sin(np.pi*u/.16)**6
        def sums(s):
            f=[];g=[]
            for y in np.array_split(s,n//64):
                C=2*np.cos(y[:,None]*z)
                f.extend(C[:,z<=T].sum(axis=1))
                g.extend((C*(z<=np.exp(y[:,None]))).sum(axis=1))
            return np.array(f),np.array(g)
        f,g=sums(s)
        l,_=sums(s+c/T)
        E=w@(f*f)
        print(T,n,*[round(x,6) for x in [w@(f*l)/E,np.sqrt(w@((f-g)**2)/E),w@(np.maximum(f,0)**2)/E]])
