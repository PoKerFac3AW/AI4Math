"""Common helpers for the Beurling test (copied/adapted from lemmaS/lscommon.py; no project files are run).
loggamma(s): vectorized complex log Gamma, Re s >= 0.5 (shift by 8 + Stirling).
coef(g1,g2): c = Gamma(rho1)Gamma(rho2)/Gamma(rho1+rho2+1), rho = 1/2 + i g.
zeros(T): ordinates of zeta zeros <= T (precomputed table in lemmaM2/).
"""
import numpy as np

import os
ZEROS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "zeros_T100000.npy")
LOG2PI = 0.5 * np.log(2 * np.pi)


def loggamma(s):
    s = np.asarray(s, dtype=np.complex128)
    acc = np.zeros_like(s)
    z = s.copy()
    for _ in range(8):
        acc -= np.log(z)
        z = z + 1.0
    zi = 1.0 / z
    zi2 = zi * zi
    ser = zi * (1 / 12 + zi2 * (-1 / 360 + zi2 * (1 / 1260 + zi2 * (-1 / 1680 + zi2 * (1 / 1188)))))
    return acc + (z - 0.5) * np.log(z) - z + LOG2PI + ser


def coef(g1, g2):
    r1 = 0.5 + 1j * np.asarray(g1, dtype=float)
    r2 = 0.5 + 1j * np.asarray(g2, dtype=float)
    return np.exp(loggamma(r1) + loggamma(r2) - loggamma(r1 + r2 + 1.0))


def zeros(Tmax):
    z = np.load(ZEROS)
    return z[z <= Tmax]


def mobius(n):
    m, k, p = 1, n, 2
    while p * p <= k:
        if k % p == 0:
            k //= p
            if k % p == 0:
                return 0
            m = -m
        p += 1
    return -m if k > 1 else m
