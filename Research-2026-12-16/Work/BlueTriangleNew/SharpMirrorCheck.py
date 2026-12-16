"""Finite beta-kernel checks. Requires NumPy and the Beurling data directory."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'beurling_test'/'code'))
from bcommon import np,zeros,loggamma,coef
# Test exact Gamma factorization including opposite shifts. The smooth shoulder
# occupies a unit on either side of each hard boundary.
def shoulder(y):
    return .5-.5*np.cos(np.pi*np.clip(y,0,1))
def check(T,h):
    g=zeros(2*T)
    a,b=g[:,None],g[None,:]
    s=a+b
    ell=2*np.log(T)
    w=shoulder(s-T)*shoulder(2*T-s)
    raw=coef(a,b)*np.exp(1j*(ell*s+h*(a-b)/T))
    sharp=raw[(s>=T)&(s<2*T)].sum()
    smooth=(raw*w).sum()
    q=np.exp(loggamma(.5+1j*g)+np.pi*g/2+1j*g*(ell-np.log(T)))
    k=w*np.exp(-np.pi*s/2-loggamma(2+1j*s)+1j*s*np.log(T))
    p=q*np.exp(1j*g*h/T)
    m=q*np.exp(-1j*g*h/T)
    hi=g>=T/2
    fac=p[hi]@k[hi,:]@m+p[~hi]@k[~hi,:][:,hi]@m[hi]
    assert abs(fac-smooth)<1.e-9
    # Fourier inversion via a truncated Fourier series on [0,4T].
    n=64*T
    u=np.arange(n)*(4*T/n)
    k0=shoulder(u-T)*shoulder(2*T-u)*np.exp(-np.pi*u/2-loggamma(2+1j*u)+1j*u*np.log(T))
    cf=np.fft.fft(k0)/n
    v=2*np.pi*np.fft.fftfreq(n,d=4*T/n)
    val=0j
    for ids in np.array_split(np.arange(n),n//512):
        z=np.exp(1j*np.outer(v[ids],g))
        val+=cf[ids]@((z[:,hi]@p[hi])*(z@m)+(z[:,~hi]@p[~hi])*(z[:,hi]@m[hi]))
    assert abs(val-smooth)<2.e-5
    print(T,h,len(g),'%.7g %.3g %.3g %.3g'%(abs(sharp),abs(sharp-smooth),abs(fac-smooth),abs(val-smooth)))
print('T h count |sharp| edge_loss factor_error Fourier_error')
for T in [64,128,256,512]:
    for h in [0.,1.5*np.pi]: check(T,h)
