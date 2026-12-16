"""Large-N behaviour of the Beurling continuous model via the zero-pair expansion.
For N with X_gamma*gamma <= N/10 on all locked zeros, S_c(N)/N = 2Re sum_{g1,g2>0} c N^{i tau}
  - 2 Re-part of the rank-one cut-off term 2*(sum_rho N^{rho-1}/rho)(sum_rho X^rho/rho) + O(N^{-1/2+o(1)})
(sec. 4.1 of beurling_test.md).  Here: locked A2 bands [T/2,T) for 64 <= T <= Tmax(ell), real zeros below 32,
compared with REAL zeros, for several ell = log N.  A = 2.5 cut-offs X = gamma^A."""
import numpy as np
from bcommon import coef, zeros

A = 2.5
rng = np.random.default_rng(11)
real = zeros(4200)


def dens(t):
    return np.log(t / (2 * np.pi)) / (2 * np.pi)


def chirp_band(T, ell):
    b = np.log(1.5 * T)
    H = lambda x: x * np.log(x) - x + x * ell - b * x
    k = np.arange(np.ceil(H(T / 2) / (2 * np.pi)), np.floor(H(T) / (2 * np.pi)))
    x = np.full(k.size, 0.75 * T)
    for _ in range(60):
        x -= (H(x) - 2 * np.pi * k) / (np.log(x) + ell - b)
    x = x[(x >= T / 2) & (x < T)]
    s = x[rng.random(x.size) < dens(x) / ((np.log(x) + ell - b) / (2 * np.pi))]
    G1, G2 = np.meshgrid(s, s, indexing="ij")
    Sb = np.sum(coef(G1.ravel(), G2.ravel()) * np.exp(1j * ell * (G1 + G2).ravel()))
    return s + (-np.angle(Sb) / 2) / (np.log(s) + ell - b)


def pairsum(g, ell, shells):
    tot = 0.0
    per = np.zeros(len(shells))
    for i in range(0, g.size, 400):
        g1 = g[i:i + 400][:, None]
        c = coef(np.broadcast_to(g1, (g1.shape[0], g.size)), np.broadcast_to(g[None, :], (g1.shape[0], g.size)))
        tau = g1 + g[None, :]
        v = 2 * (c * np.exp(1j * ell * tau)).real
        tot += v.sum()
        for j, (lo, hi) in enumerate(shells):
            per[j] += v[(tau >= lo) & (tau < hi)].sum()
    return tot, per


out = []
for ell in (20.0, 25.0, 30.0, 40.0, 60.0):
    N = np.exp(ell)
    gcap = (N / 10) ** (1 / (A + 1))
    Tmax = 2 ** int(np.floor(np.log2(min(gcap, 4096))))
    Ts = [2.0 ** k for k in range(6, int(np.log2(Tmax)) + 1)]
    top = Tmax  # zeros above Tmax: none (keeps all X*gamma <= N/10)
    shells = [(T, 2 * T) for T in Ts]
    for name in ("REAL", "A2"):
        if name == "REAL":
            g = real[real < top]
        else:
            g = np.sort(np.concatenate([real[real < 32]] + [chirp_band(T, ell) for T in Ts]))
        tot, per = pairsum(g, ell, shells)
        # rank-one cut-off correction: -2 Re[ 2 (sum_rho N^{rho-1}/rho)(sum_rho X^rho/rho) ] over rho and conj
        rho = 0.5 + 1j * g
        X = g ** A
        L1 = 2 * np.sum(N ** (rho - 1) / rho).real  # sum over rho and conj (real)
        L2 = 2 * np.sum(np.exp(rho * np.log(X)) / rho).real
        corr = -2 * L1 * L2
        D = np.max(np.abs(np.exp(1j * np.outer(np.linspace(ell - np.log(8), ell, 3000), g)) @ (1 / g)))
        s = (f"ell={ell:4.0f} {name:4s} #zeros={g.size:5d} Tmax={int(Tmax):5d} max X*g/N={np.max(X*g)/N:.1e} "
             f"sum 2Re kappa = {tot:+7.3f}  (0.052*sum log^2 T over locked shells = {0.052*sum(np.log(T)**2 for T in Ts):6.2f}) "
             f"cutoff corr = {corr:+.1e}  max|D| = {D:.2f}")
        print(s, flush=True)
        out.append(s)
        out.append("      per shell 2Re kappa_T/log^2T: " + " ".join(f"{p/np.log(T)**2:+.3f}" for p, T in zip(per, Ts)))
        print(out[-1], flush=True)
open("b2_growth_out.txt", "w").write("\n".join(out) + "\n")
