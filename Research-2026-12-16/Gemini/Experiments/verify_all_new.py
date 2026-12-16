import math, cmath, random, struct

# 1. Verify Theorem 2: Clipped Random-Sign Hilbert Chirp satisfies f(n) >= -1,
#    small prefix, RH-like band energy, yet S(N) retains ~70% of full signed energy!
def test_clipped_chirp(N=2048, seed=42):
    rng = random.Random(seed)
    L = math.log(2 * N)
    # Construct mid-band frequencies k in [k_lo, k_hi]
    k_lo = max(2, int(math.exp(L**(2/3)) * 0.5))
    k_hi = max(k_lo + 4, int(N / (L**2)))
    # Target Fourier coefficients: eps_k * sqrt(N)*L * exp(i*(pi*k + pi/4)) for k in [k_lo, k_hi]
    # Note: e(N*alpha/2) = e(k/2) = (-1)^k for alpha = k/N
    g = [0.0] * N
    amp = math.sqrt(N) * L / N  # per bin
    # Scale so RMS(g) ~ 1
    n_bins = k_hi - k_lo + 1
    scale = 1.0 / math.sqrt(2.0 * n_bins)
    eps = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(n_bins)]
    for n in range(N):
        s = 0.0
        for idx, k in enumerate(range(k_lo, k_hi + 1)):
            # Real part of 2 * eps_k * exp(2*pi*i*(n - N/2)*k/N + i*pi/4)
            ang = 2.0 * math.pi * (n - N / 2.0) * k / N + math.pi / 4.0
            s += 2.0 * eps[idx] * scale * math.cos(ang)
        g[n] = s

    # Clip at -1 and recenter to mean 0, then rescale slightly so min >= -1 exactly
    c_raw = [max(v, -1.0) for v in g]
    mean_c = sum(c_raw) / N
    c = [v - mean_c for v in c_raw]
    min_c = min(c)
    if min_c < -1.0:
        c = [v / (-min_c) for v in c]

    # Compute mid-band signed integral sum_{k_lo..k_hi} Im(f_hat(k/N)^2) / (2*pi*k/N)
    # vs absolute energy sum_{k_lo..k_hi} |f_hat(k/N)|^2 / (2*pi*k/N)
    def band_stats(seq):
        signed = 0.0
        energy = 0.0
        for k in range(k_lo, k_hi + 1):
            fh = 0j
            for n in range(N):
                fh += seq[n] * cmath.exp(2j * math.pi * n * k / N)
            val = fh * fh * cmath.exp(-2j * math.pi * N * k / N)  # e(-k)=1
            signed += val.imag / (2.0 * math.pi * k)
            energy += (abs(fh) ** 2) / (2.0 * math.pi * k)
        return signed, energy

    sg, eg = band_stats(g)
    sc, ec = band_stats(c)
    # Also compute exact triangle sum S(N) = sum_{1<=a,b, a+b<=N} c[a]*c[b]
    # (1-indexed: shift by 1)
    pref = [0.0] * (N + 1)
    for i in range(1, N):
        pref[i] = pref[i - 1] + c[i]
    S_c = sum(c[a] * pref[N - a] for a in range(1, N))
    S_g = 0.0
    pref_g = [0.0] * (N + 1)
    for i in range(1, N):
        pref_g[i] = pref_g[i - 1] + g[i]
    S_g = sum(g[a] * pref_g[N - a] for a in range(1, N))

    print(f"=== Theorem 2 Verification (Clipped Hilbert Chirp, N={N}, k in [{k_lo},{k_hi}]) ===")
    print(f"Unclipped g: min={min(g):.3f}, max={max(g):.3f}, signed/energy={sg/eg:.4f}, S(N)={S_g:.2f}")
    print(f"Clipped   c: min={min(c):.3f}, max={max(c):.3f}, signed/energy={sc/ec:.4f}, S(N)={S_c:.2f}")
    print(f"Retention of signed/energy after enforcing c(n) >= -1: {(sc/ec)/(sg/eg)*100:.1f}%")

# 2. Verify Theorem 3: Exact Fourier identity for Window Doubling rho_a on real zeta zeros!
def load_npy_1d_float64(path):
    with open(path, "rb") as f:
        magic = f.read(6)
        assert magic == b"\x93NUMPY"
        major, minor = struct.unpack("<BB", f.read(2))
        hlen = struct.unpack("<H", f.read(2))[0] if major == 1 else struct.unpack("<I", f.read(4))[0]
        header = f.read(hlen).decode("latin1")
        data = f.read()
        n = len(data) // 8
        return struct.unpack(f"<{n}d", data)

def test_rho_fourier():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    # Test on T = 128 (t=7, 69 zeros in (128, 256]), X = 2^11, a = 0.25
    T = 128.0
    g = [z for z in zeros if T < z <= 2 * T]
    m = len(g)
    omega = 11.0 * math.log(2.0)
    a = 0.25

    # Exact E(a) and E(2a) from pair sum
    def E_pair(win):
        s = m * 1.0
        for i in range(m):
            gi = g[i]
            for j in range(i + 1, m):
                d = g[j] - gi
                if d >= win:
                    break
                s += 2.0 * (1.0 - d / win) * math.cos(omega * d)
        return s / m

    Ea = E_pair(a)
    E2a = E_pair(2 * a)
    rho_exact = (E2a - Ea) / Ea

    # Numerical quadrature of Fourier formula:
    # E(a) = (1/(2*pi*m)) int a sinc^2(av/2) |P(v)|^2 dv
    # E(2a)-E(a) = (1/(2*pi*m)) int a sinc^2(av/2) cos(av) |P(v)|^2 dv
    # Integrate over [-V, V] with step dv
    V = 80.0
    steps = 16000
    dv = 2.0 * V / steps
    num = 0.0
    den = 0.0
    for k in range(steps):
        v = -V + (k + 0.5) * dv
        # P(v) = sum exp(i * gamma * (omega + v))
        re = 0.0
        im = 0.0
        w = omega + v
        for gi in g:
            ang = gi * w
            re += math.cos(ang)
            im += math.sin(ang)
        p2 = re * re + im * im
        x = 0.5 * a * v
        sinc = 1.0 if abs(x) < 1e-12 else math.sin(x) / x
        kern = a * sinc * sinc
        den += kern * p2
        num += kern * math.cos(a * v) * p2
    Ea_four = den * dv / (2.0 * math.pi * m)
    dE_four = num * dv / (2.0 * math.pi * m)
    rho_four = num / den
    print(f"\n=== Theorem 3 Verification (Exact Fourier Identity for rho_a, T={int(T)}, m={m}, a={a}) ===")
    print(f"E(a)   pair={Ea:.8f}, fourier={Ea_four:.8f}, err={abs(Ea-Ea_four):.2e}")
    print(f"dE     pair={E2a-Ea:.8f}, fourier={dE_four:.8f}, err={abs((E2a-Ea)-dE_four):.2e}")
    print(f"rho_a  pair={rho_exact:.8f}, fourier={rho_four:.8f}, err={abs(rho_exact-rho_four):.2e}")

if __name__ == "__main__":
    test_clipped_chirp()
    test_rho_fourier()
