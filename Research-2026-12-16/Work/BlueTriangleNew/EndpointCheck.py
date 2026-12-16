"""Finite checks for VisibilityEndpoint.md, using the supplied zero table."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'beurling_test'/'code'))
from bcommon import np,zeros
g=zeros(100000)
# Check monotone timing, signed increments and total log time.
a=3.
d=1/(100*np.log(4))
H=90000.
z=g[(g>H)&(g<=H+100)]
u=H+d*(np.ceil((z-H)/d)-1)
for sign in [1,-1]:
    v=np.log(a)
    vals=[]
    for r in np.unique(u):
        v+=((np.angle(.5+1j*r)+(np.pi if sign<0 else 0)-v*r)%(2*np.pi))/r
        vals.append(v)
    v=np.array(vals)[np.searchsorted(np.unique(u),u)]
    c=np.exp(1j*z*v)*np.abs(.5+1j*z)/(.5+1j*z)
    assert (np.diff(v)>=0).all() and (sign*c.real).min()>.999
    print('sign',sign,'ordinates',len(z),'minimum aligned cosine',round((sign*c.real).min(),10),'last activation',round(np.exp(v[-1]),8))
# Independent physical and spectral evaluation using w=(1-r^2)^4 on [-1,1].
V=180
z=g[g<=V]
r,wt=np.polynomial.legendre.leggauss(320)
w=(1-r*r)**4
w2=-8*(1-r*r)**3+48*r*r*(1-r*r)**2
s=r+np.log(V)+2
P=np.exp(1j*np.outer(s,z))
K=4/(4+(z[:,None]-z)**2)
F=np.sum((P@K)*P.conj(),axis=1).real
lhs=(wt*w)@(abs(P.sum(axis=1))**2)
rhs=(wt*(w-w2/4))@F
print('local moment',lhs,'inversion',rhs,'relative error',abs(rhs/lhs-1))
assert abs(rhs/lhs-1)<1e-10
