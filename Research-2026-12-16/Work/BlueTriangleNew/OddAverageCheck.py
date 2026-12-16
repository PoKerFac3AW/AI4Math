"""Finite tests of the averaged odd kernel, using genuine Mangoldt values."""
from math import isqrt
import numpy as np


def kernel(h, alpha):
    x = np.pi * alpha
    out = np.zeros_like(alpha, dtype=complex)
    nz = alpha != 0
    out[nz] = (1j * np.exp(-1j*x[nz]) * np.sin(h*x[nz])**4
               / (h*h*np.sin(x[nz])**3))
    return out


def run(X):
    N = 16*X
    prime = np.ones(3*X+1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(3*X)+1):
        if prime[p]:
            prime[p*p::p] = False
    f = np.zeros(N)
    f[1:3*X+1] = -1
    for p in np.flatnonzero(prime):
        q = int(p)
        while q <= 3*X:
            f[q] += np.log(p)
            q *= int(p)
    # IFFT reconstructs coefficients with exp(+2 pi i n alpha).
    alpha = -np.fft.fftfreq(N)
    P = np.fft.fft(f)
    centers = np.arange(X, 2*X)
    worst = 0.0
    tail_totals = {B: np.zeros(X) for B in (1, 2, 4, 8)}
    h = 1
    while h <= X//2:
        D = h*np.sinc(h*alpha)**2/np.sinc(alpha)**2
        d = np.fft.ifft(P**2*D/(2*X)).real
        prefix = np.r_[0., np.cumsum(d)]
        direct = ((prefix[centers+1]-prefix[centers-h+1])
                  -(prefix[centers+h+1]-prefix[centers+1]))/(2*h)
        K = kernel(h, alpha)
        fast = np.fft.ifft(P**2*K/(2*X)).real[centers]
        worst = max(worst, float(np.max(np.abs(direct-fast))))
        for B in tail_totals:
            tail = np.fft.ifft(P**2*K*(h*np.abs(alpha)>=B)/(2*X)).real
            tail_totals[B] += np.abs(tail[centers])
        # Deterministic off-grid points check the kernel before integration.
        test = np.r_[np.linspace(-.49931, -.00017, 191),
                     np.linspace(.00013, .49917, 193)]
        z = np.exp(2j*np.pi*test)
        box = (z**h-1)/(z-1)
        signed = (1-z**(-h))*box/(2*h)
        algebra = abs(box)**2/h*signed
        np.testing.assert_allclose(kernel(h, test), algebra, atol=2e-8, rtol=2e-9)
        t = np.abs(test)
        assert np.all(abs(kernel(h, test)) <= np.pi*h*h*t*(1+1e-10))
        assert np.all(abs(kernel(h, test)) <= 1/(8*h*h*t**3)*(1+1e-10))
        h *= 2
    assert worst < 1e-8
    print('X', X, 'all-scale/all-center reconstruction error', f'{worst:.3e}')
    L = np.log(2*X)
    for B, values in tail_totals.items():
        print('B', B, 'max sum abs high tails', f'{max(values):.8f}',
              'normalized by L^3/B^2', f'{max(values)*B*B/L**3:.8f}')


if __name__ == '__main__':
    for X in (1024, 4096, 16384):
        run(X)
