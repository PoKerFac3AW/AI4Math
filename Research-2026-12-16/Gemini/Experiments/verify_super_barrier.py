import math, cmath, random

def build_selberg_majorant(N, z):
    # Simple exact non-negative Selberg-type majorant: indicator of z-rough integers normalized to mean 1
    # (for small z, e.g. z=7 or 11, exact periodicity gives O(1) prefix error!)
    primes = []
    for p in range(2, z + 1):
        if all(p % q != 0 for q in primes):
            primes.append(p)
    dens = 1.0
    for p in primes:
        dens *= (1.0 - 1.0 / p)
    w = [0.0] * (N + 1)
    for n in range(1, N + 1):
        if all(n % p != 0 for p in primes):
            w[n] = 1.0 / dens
    return w, primes, dens

def verify_super_barrier(N=2048, z=11, seed=7):
    rng = random.Random(seed)
    L = math.log(2 * N)
    w, primes, dens = build_selberg_majorant(N, z)

    k_lo = max(2, int(math.exp(L**(2/3)) * 0.5))
    k_hi = max(k_lo + 4, int(N / (L**2)))
    n_bins = k_hi - k_lo + 1
    scale = 1.0 / math.sqrt(2.0 * n_bins)
    eps = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(n_bins)]

    g = [0.0] * (N + 1)
    for n in range(1, N + 1):
        s = 0.0
        for idx, k in enumerate(range(k_lo, k_hi + 1)):
            ang = 2.0 * math.pi * (n - N / 2.0) * k / N + math.pi / 4.0
            s += 2.0 * eps[idx] * scale * math.cos(ang)
        g[n] = s

    # Clip g at -1 and recenter so 1 + g_tilde >= 0 everywhere and mean(g_tilde) = 0
    gt_raw = [max(v, -1.0) for v in g[1:]]
    mu = sum(gt_raw) / N
    gt = [0.0] + [v - mu for v in gt_raw]
    mmin = min(gt[1:])
    if mmin < -1.0:
        gt = [0.0] + [v / (-mmin) for v in gt[1:]]

    # Form f_adv(n) = w(n) * (1 + gt(n)) - 1
    f_adv = [0.0] + [w[n] * (1.0 + gt[n]) - 1.0 for n in range(1, N + 1)]
    # Check C1: f_adv(n) >= -1 everywhere
    min_f = min(f_adv[1:])
    # Check C4: f_adv(n) == -1 on all multiples of primes <= z
    mult_err = max(abs(f_adv[n] + 1.0) for n in range(1, N + 1) if any(n % p == 0 for p in primes))
    # Check C2: max prefix |F(t)| / (sqrt(N)*L)
    pref = [0.0] * (N + 1)
    for n in range(1, N + 1):
        pref[n] = pref[n - 1] + f_adv[n]
    max_pref = max(abs(x) for x in pref)

    # Check mid-band signed vs energy
    signed = 0.0
    energy = 0.0
    for k in range(k_lo, k_hi + 1):
        fh = 0j
        for n in range(1, N + 1):
            fh += f_adv[n] * cmath.exp(2j * math.pi * n * k / N)
        val = fh * fh * cmath.exp(-2j * math.pi * N * k / N)
        signed += val.imag / (2.0 * math.pi * k)
        energy += (abs(fh) ** 2) / (2.0 * math.pi * k)

    # Exact S(N) and Cramér RMS over M = 1..N
    S_vals = []
    for M in range(1, N + 1):
        # Use FFT-free direct for M=N, sample every 16 for RMS
        if M == N or M % 16 == 0:
            sM = sum(f_adv[a] * pref[M - a] for a in range(1, M))
            S_vals.append((M, sM))
    S_N = [v for M, v in S_vals if M == N][0]
    rms_S = math.sqrt(sum(v * v for _, v in S_vals) / len(S_vals))

    print(f"=== Theorem 7 Verification (Selberg z-rough Hilbert Chirp, N={N}, z={z}, primes={primes}) ===")
    print(f"(C1) min f_adv = {min_f:.6f} (>= -1.0 exact!)")
    print(f"(C4) max |f_adv + 1| on multiples of p<={z} = {mult_err:.2e}")
    print(f"(C2) max |prefix| = {max_pref:.2f} (vs sqrt(N)*L = {math.sqrt(N)*L:.2f})")
    print(f"Mid-band signed/energy = {signed/energy:.4f} (abs ratio = {abs(signed)/energy*100:.1f}%)")
    print(f"(C6) S(N) = {S_N:.2f}, RMS(S(M)) = {rms_S:.2f}, peak/RMS ratio = {abs(S_N)/rms_S:.2f}x")

if __name__ == "__main__":
    verify_super_barrier()
