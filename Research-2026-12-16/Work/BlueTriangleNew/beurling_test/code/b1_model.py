"""Beurling test: continuous Beurling system with prescribed critical-line spectrum (cut-off explicit formula),
then stratified random discretisation into genuine discrete Beurling primes.

usage: python b1_model.py e [seed]      (target N0 = 2^e, cut-off X_gamma = gamma^A, A = 2.5)

Continuous model (x >= 1):
  dpsi_c = (1 - 1/x) dx - sum_{gamma>0, X_gamma <= x} 2 Re x^{rho-1} dx,   X_gamma = gamma^A
  dPi_c  = dpsi_c / log x ;  zeta_c(s) = s/(s-1) * prod_gamma exp(-E1((s-rho) log X_gamma)) * (conj)
Discrete model: F = sum_j mu(j)/j Pi_c(x^{1/j}); p_k = F^{-1}(k-1+U_k) (one prime per unit F-mass cell).
S(N) = int int_{a,b>=1, a+b<=N} (dpsi(a)-da)(dpsi(b)-db).
Models of the spectrum: REAL (zeta zeros), A2 (chirped-lattice locked bands, lemmaS sec 5.2), SLIP (same lattice, random
offset every 4 sites, not aligned).
"""
import numpy as np, sys, time
from bcommon import coef, zeros, mobius

A = 2.5
e = int(sys.argv[1])
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
rng = np.random.default_rng(seed)
N0 = 2.0 ** e
ell = np.log(N0)
XMAX = 1.1 * N0
GMAX = XMAX ** (1 / A)
real = zeros(GMAX)
TL = 16.0  # locked bands [T/2,T) for T = 32, 64, ... <= N0^{1/A}/4
Tlist = []
T = 32.0
while T <= N0 ** (1 / A) / 4:
    Tlist.append(T)
    T *= 2
out = []


def P(s):
    print(s, flush=True)
    out.append(s)


def dens(t):
    return np.log(t / (2 * np.pi)) / (2 * np.pi)


def chirp_band(T, slipK=None):
    b = np.log(1.5 * T)
    H = lambda x: x * np.log(x) - x + x * ell - b * x
    k = np.arange(np.ceil(H(T / 2) / (2 * np.pi)), np.floor(H(T) / (2 * np.pi)))
    tgt = 2 * np.pi * k
    if slipK:
        blocks = np.arange(k.size) // slipK
        tgt = tgt + rng.uniform(0, 2 * np.pi, blocks.max() + 1)[blocks]
    x = np.full(k.size, 0.75 * T)
    for _ in range(60):
        x -= (H(x) - tgt) / (np.log(x) + ell - b)
    x = x[(x >= T / 2) & (x < T)]
    p = dens(x) / ((np.log(x) + ell - b) / (2 * np.pi))
    s = x[rng.random(x.size) < p]
    if not slipK:  # align band: rotate common offset so that its self-pair sum is positive real
        G1, G2 = np.meshgrid(s, s, indexing="ij")
        Sb = np.sum(coef(G1.ravel(), G2.ravel()) * np.exp(1j * ell * (G1 + G2).ravel()))
        s = s + (-np.angle(Sb) / 2) / (np.log(s) + ell - b)
    return s


def model(name):
    if name == "REAL":
        return real
    keep = real[(real < TL) | (real >= Tlist[-1])] if Tlist else real
    bands = [chirp_band(T, None if name == "A2" else 4) for T in Tlist]
    return np.sort(np.concatenate([keep] + bands))


def pair_sum(g, Ns):
    """2 Re sum_{g1,g2>0} c(g1,g2) N^{i(g1+g2)} for each N in Ns."""
    G1, G2 = np.meshgrid(g, g, indexing="ij")
    c = coef(G1.ravel(), G2.ravel())
    tau = (G1 + G2).ravel()
    res = np.empty(len(Ns))
    for i in range(0, len(Ns), 16):
        lN = np.log(np.asarray(Ns[i:i + 16]))[:, None]
        res[i:i + 16] = 2 * (np.exp(1j * lN * tau[None, :]) @ c).real
    return res


def run(name):
    t0 = time.time()
    g = model(name)
    X = g ** A
    # ---------------- continuous model on x-grid ----------------
    h = 8.0 if e >= 22 else 2.0
    J = int(np.ceil((XMAX - 1) / h))
    x = 1 + h * np.arange(J + 1)
    lx = np.log(x)
    Z1 = np.zeros(J + 1)
    nu = -lx.copy()  # nu = psi_c(x) - (x-1)
    for gi, Xi in zip(g, X):
        i0 = np.searchsorted(x, Xi)
        if i0 > J:
            continue
        ph = gi * lx[i0:]
        sq = np.sqrt(x[i0:])
        Z1[i0:] += 2 * np.cos(ph) / sq
        rho = 0.5 + 1j * gi
        nu[i0:] -= 2 * ((sq * np.exp(1j * ph) - np.sqrt(Xi) * np.exp(1j * gi * np.log(Xi))) / rho).real
    dpsi = 1 - 1 / x - Z1
    nup = -1 / x - Z1
    big = x >= 1000
    pos_min = dpsi[x >= 2].min()
    psi_c_err = np.max(np.abs(nu[big] - 1) / np.sqrt(x[big]))
    Lf = 1 << int(np.ceil(np.log2(2 * (J + 1))))
    conv = np.fft.irfft(np.fft.rfft(nu, Lf) * np.fft.rfft(nup, Lf), Lf)[:J + 1]
    Sc = h * (conv - 0.5 * nu * nup[0])
    Ngrid = 2 + h * np.arange(J + 1)
    m0 = int(round((N0 - 2) / h))
    # ---------------- ideal pair sums ----------------
    sel = np.arange(m0 - int(0.02 * N0 / h), m0 + int(0.02 * N0 / h) + 1, max(1, int(0.0004 * N0 / h)))
    act = g[X <= N0]
    full = g[X <= N0 / 20]
    ideal = pair_sum(act, Ngrid[sel])
    ideal_full = pair_sum(full, Ngrid[sel])
    bandpart = {}
    for T in Tlist:
        b = g[(g >= T / 2) & (g < T)]
        bandpart[T] = pair_sum(b, [N0])[0] if b.size else 0.0
    # linear sum proxy D(y) = |sum_{active} y^{i g}/g|, y in [N0/8, N0]
    ly = np.linspace(ell - np.log(8), ell, 4000)
    D = np.abs(np.exp(1j * np.outer(ly, act)) @ (1 / act))
    # ---------------- discrete model ----------------
    dv = 1e-5
    v = np.arange(0, np.log(XMAX) + 1e-3, dv)
    w = np.where(v > 0, np.expm1(v) / np.where(v > 0, v, 1), 1.0)
    Pi0 = np.concatenate([[0], np.cumsum(0.5 * (w[1:] + w[:-1]) * dv)])
    integ = np.where(x >= 2, Z1 / lx, 0.0)
    Pi1x = -np.concatenate([[0], np.cumsum(0.5 * (integ[1:] + integ[:-1]) * h)])
    Pic = Pi0 + np.interp(np.exp(v), x, Pi1x)
    F = np.zeros_like(v)
    for j in range(1, 61):
        mu = mobius(j)
        if mu:
            F += mu / j * np.interp(v / j, v, Pic)
    mono = bool(np.all(np.diff(F) > 0))
    K = int(F[-1])
    U = rng.random(K)
    U[:10] = 0.5
    vp = np.interp(np.arange(K) + U, F, v)
    p = np.exp(vp)
    qs, ws, ms = [], [], []
    m = 1
    while True:
        pm = p[p ** m <= XMAX]
        if pm.size == 0:
            break
        qs.append(pm ** m); ws.append(np.log(pm)); ms.append(np.full(pm.size, m))
        m += 1
    q = np.concatenate(qs); wq = np.concatenate(ws); mq = np.concatenate(ms)
    o = np.argsort(q); q, wq, mq = q[o], wq[o], mq[o]
    cw = np.concatenate([[0], np.cumsum(wq)])
    cqw = np.concatenate([[0], np.cumsum(wq * q)])

    def psiP(y):
        return cw[np.searchsorted(q, y, "right")]

    xs = np.exp(np.linspace(np.log(1000), np.log(XMAX), 3000))
    psi_P_err = np.max(np.abs(psiP(xs) - xs) / np.sqrt(xs))
    dPc = np.max(np.abs(psiP(xs) - (np.interp(xs, x, nu) + xs - 1)))

    def SP(N):
        Y = N - 1
        k = np.searchsorted(q, Y, "right")
        qq, ww = q[:k], wq[:k]
        yv = N - qq
        t1 = np.sum(ww * (psiP(yv) - (yv - 1)))
        intnu = (Y * cw[k] - cqw[k]) - (Y - 1) ** 2 / 2
        return t1 - intnu

    selP = sel[::2]
    SPv = np.array([SP(Ngrid[i]) for i in selP])
    # ---------------- integer counts via exp* on u-grid ----------------
    Mb = 1 << 22
    Uu = np.log(XMAX)
    du = Uu / Mb
    uk = du * np.arange(Mb)
    xk = np.exp(uk)
    us = np.arange(0, Uu + 1e-3, 1e-4)  # exact zero sum on a fine u-grid (coarse x-grid interpolation biases rho by ~1e-5)
    xs_ = np.exp(us)
    Zs = np.zeros_like(us)
    for gi, Xi in zip(g, X):
        mm = xs_ >= Xi
        Zs[mm] += 2 * np.cos(gi * us[mm]) / np.sqrt(xs_[mm])
    Z1u = np.interp(uk, us, Zs)
    pic = np.where(uk > 0, (1 - 1 / xk - Z1u) / np.where(uk > 0, uk, 1), 1.0)
    mu_c = pic * du
    mu_c[0] *= 0.5
    mu_P = np.zeros(Mb)
    np.add.at(mu_P, np.minimum(np.rint(np.log(q) / du).astype(int), Mb - 1), 1.0 / (mq * q))

    def expstar(mu):
        Ef = np.zeros(Mb); Ef[0] = 1.0
        term = Ef.copy()
        fm = np.fft.rfft(mu, 2 * Mb)
        for kk in range(1, 60):
            term = np.fft.irfft(np.fft.rfft(term, 2 * Mb) * fm, 2 * Mb)[:Mb] / kk
            Ef += term
            if np.abs(term).sum() < 1e-14:
                break
        return np.cumsum(xk * Ef)

    import mpmath as mp
    logG1 = 0.0
    for gi, Xi in zip(g, X):
        logG1 -= 2 * float(mp.re(mp.e1((1 - (0.5 + 1j * gi)) * np.log(Xi))))
    G1 = np.exp(logG1)
    Nc = expstar(mu_c)
    NP = expstar(mu_P)
    rhoP0 = G1 * np.exp(mu_P.sum() - mu_c.sum())
    s2 = xk > 2 ** 14
    rhoP = np.mean(NP[s2] / xk[s2])  # fitted (rhoP0 inherits quadrature error of mu_c)
    nerr = []
    for kk in range(10, e + 1):
        mk = (xk >= 2 ** kk) & (xk < 2 ** (kk + 1))
        nerr.append((kk, np.max(np.abs(Nc[mk] - G1 * xk[mk]) / np.sqrt(xk[mk])),
                     np.max(np.abs(NP[mk] - rhoP * xk[mk]) / np.sqrt(xk[mk]))))
    # ---------------- report ----------------
    iN0 = np.argmin(np.abs(Ngrid[sel] - N0))
    P(f"\n=== model {name}, N0=2^{e}, A={A}, #zeros={g.size} (active at N0: {act.size}, fully active: {full.size}), "
      f"locked bands T={Tlist}  [{time.time()-t0:.0f}s]")
    P(f" positivity: min dpsi_c/dx over x>=2 = {pos_min:.4f};  max|psi_c-x|/sqrt x (x>=1e3) = {psi_c_err:.3f};  "
      f"max_y |D(y)| = {D.max():.3f} (sum 1/g = {np.sum(1/act):.2f})")
    P(f" discrete: #primes={K}, F monotone={mono}, max|psi_P-x|/sqrt x = {psi_P_err:.3f}, max|psi_P-psi_c| = {dPc:.2f}")
    P(f" zeta_c residue G(1) = {G1:.6f}, rho_P (fit) = {rhoP:.6f}, G(1)exp(R(1)) from masses = {rhoP0:.6f}")
    P(" N-count error  k: max|N_c-G(1)x|/sqrt x , max|N_P-rho_P x|/sqrt x  on [2^k,2^k+1):")
    P("   " + "  ".join(f"{kk}:{a:.3f}/{b:.3f}" for kk, a, b in nerr))
    P(f" at N0: S_c/N = {Sc[m0]/Ngrid[m0]:+.4f}, S_P/N = {SP(Ngrid[m0])/Ngrid[m0]:+.4f}, "
      f"ideal pair sum (X<=N0) = {ideal[iN0]:+.4f}, ideal (X<=N0/20) = {ideal_full[iN0]:+.4f}")
    P(" locked-band self-pair 2Re kappa_T at N0: " + ", ".join(f"T={int(T)}:{bandpart[T]:+.3f} (log^2T={np.log(T)**2:.1f})" for T in Tlist))
    win = Sc[sel] / Ngrid[sel]
    P(f" window |log N - log N0| <= 0.02: S_c/N  mean {win.mean():+.3f} sd {win.std():.3f} max {win.max():+.3f} min {win.min():+.3f}")
    dd = SPv / Ngrid[selP] - Sc[selP] / Ngrid[selP]
    P(f"   (S_P - S_c)/N over {len(selP)} N in window: mean {dd.mean():+.4f} sd {dd.std():.4f} max|.| {np.abs(dd).max():.4f}")
    P(f"   corr(S_c/N, ideal) = {np.corrcoef(win, ideal)[0,1]:.3f}, rms(S_c/N - ideal) = {np.sqrt(np.mean((win-ideal)**2)):.3f}")
    wide = np.arange(int((N0 / 8) / h), J - 10, max(1, int(N0 / 4000 / h)))
    P(f" wide range N in [N0/8, 1.1 N0]: max|S_c/N| = {np.max(np.abs(Sc[wide]/Ngrid[wide])):.3f} at N/N0 = "
      f"{Ngrid[wide][np.argmax(np.abs(Sc[wide]/Ngrid[wide]))]/N0:.4f}; rms {np.sqrt(np.mean((Sc[wide]/Ngrid[wide])**2)):.3f}")
    np.savez(f"b1_e{e}_{name}_s{seed}.npz", Ngrid=Ngrid[sel], Sc=Sc[sel], ideal=ideal, NselP=Ngrid[selP], SP=SPv,
             Nwide=Ngrid[wide], Scwide=Sc[wide])


if __name__ == "__main__":
    for nm in (sys.argv[3].split(",") if len(sys.argv) > 3 else ["REAL", "A2", "SLIP"]):
        run(nm)
    open(f"b1_e{e}_s{seed}_out.txt", "w").write("\n".join(out) + "\n")
