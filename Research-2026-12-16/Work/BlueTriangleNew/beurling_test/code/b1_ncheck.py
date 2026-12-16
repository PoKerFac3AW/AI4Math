"""Check of the integer count N_c(x) of the continuous system (REAL spectrum, A=2.5, x <= 1.1*2^24):
dependence on the u-bin size and comparison of G(1) (analytic) with a fitted constant."""
import numpy as np, mpmath as mp
from bcommon import zeros

A = 2.5
XMAX = 1.1 * 2.0 ** 24
g = zeros(XMAX ** (1 / A))
X = g ** A
logG1 = -sum(2 * float(mp.re(mp.e1((0.5 - 1j * gi) * np.log(Xi)))) for gi, Xi in zip(g, X))
G1 = np.exp(logG1)
print("G(1) =", repr(G1))


def Z1(xv):
    out = np.zeros_like(xv)
    lx = np.log(xv)
    for gi, Xi in zip(g, X):
        m = xv >= Xi
        out[m] += 2 * np.cos(gi * lx[m]) / np.sqrt(xv[m])
    return out


for logM in (20, 21, 22):
    Mb = 1 << logM
    U = np.log(XMAX)
    du = U / Mb
    uk = du * np.arange(Mb)
    xk = np.exp(uk)
    # exact zero sum on a subsample, linear interpolation in u (oscillation period in u is 2pi/gamma >= 0.008)
    us = np.arange(0, U + 1e-3, 1e-4)
    Zs = Z1(np.exp(us))
    Zu = np.interp(uk, us, Zs)
    pic = np.where(uk > 0, (1 - 1 / xk - Zu) / np.where(uk > 0, uk, 1), 1.0)
    mu = pic * du
    mu[0] *= 0.5
    E = np.zeros(Mb); E[0] = 1
    term = E.copy(); fm = np.fft.rfft(mu, 2 * Mb)
    for k in range(1, 60):
        term = np.fft.irfft(np.fft.rfft(term, 2 * Mb) * fm, 2 * Mb)[:Mb] / k
        E += term
        if np.abs(term).sum() < 1e-15:
            break
    N = np.cumsum(xk * E)
    sel = xk > 2 ** 12
    rfit = np.sum(N[sel] * xk[sel] ** 0.0) / np.sum(xk[sel])  # crude
    # least squares rho for N - rho x over [2^14, XMAX] weighted by 1/x
    s2 = (xk > 2 ** 14)
    rls = np.sum(N[s2] / xk[s2]) / s2.sum()
    line = f"M=2^{logM}: rho_ls={rls:.8f} (G1-rho_ls)/G1={(G1-rls)/G1:+.2e}; max|N-G1 x|/sqrt x, max|N-rho_ls x|/sqrt x per octave:"
    print(line)
    print("   " + "  ".join(f"{k}:{np.max(np.abs(N[m]-G1*xk[m])/np.sqrt(xk[m])):.3f}/{np.max(np.abs(N[m]-rls*xk[m])/np.sqrt(xk[m])):.3f}"
                           for k in range(12, 25) for m in [(xk >= 2 ** k) & (xk < 2 ** (k + 1))]))
