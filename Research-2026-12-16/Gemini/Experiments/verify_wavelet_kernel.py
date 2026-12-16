import math, cmath

def make_f(limit):
    f = [-1.0] * (limit + 1)
    f[0] = 0.0
    comp = bytearray(limit + 1)
    for n in range(2, limit + 1):
        if comp[n]:
            continue
        for m in range(2 * n, limit + 1, n):
            comp[m] = 1
        q = n
        lp = math.log(n)
        while q <= limit:
            f[q] += lp
            q *= n
    return f

def F_h(f, h, m):
    # (T_h * f)(m) = sum_{|j|<h} (1 - |j|/h) f(m - j)
    s = 0.0
    lim = len(f) - 1
    for j in range(-h + 1, h):
        idx = m - j
        if 0 <= idx <= lim:
            s += (1.0 - abs(j) / h) * f[idx]
    return s

def D_bar_physical(f, N, h):
    # Compute D_bar_h(N) from exact physical formula:
    # (1/(4h)) sum_m F_h(m)(F_h(N-h-m) - F_h(N+h-m))
    # + (1/(16h)) sum_m F_h(m)(F_h(N-2h-m) - F_h(N+2h-m))
    lo = -2 * h
    hi = N + 4 * h
    Fm = {m: F_h(f, h, m) for m in range(lo, hi + 1)}
    s1 = 0.0
    s2 = 0.0
    for m in range(lo, hi + 1):
        v = Fm[m]
        if v == 0.0:
            continue
        s1 += v * (Fm.get(N - h - m, 0.0) - Fm.get(N + h - m, 0.0))
        s2 += v * (Fm.get(N - 2 * h - m, 0.0) - Fm.get(N + 2 * h - m, 0.0))
    return s1 / (4.0 * h) + s2 / (16.0 * h)

def D_bar_shift_avg(f, N, h):
    # Direct average of sum_r D_{h,r}^{(s)} over s = 0..2h-1
    # Z_{h,r}^{(s)} = (F_h(rh+s), F_h(N - rh - s))
    total = 0.0
    for s in range(2 * h):
        # r runs over all integers where support overlaps
        r_min = -4
        r_max = N // (2 * h) + 4
        layer_sum = 0.0
        for r in range(r_min, r_max + 1):
            ax = F_h(f, h, (2 * r - 1) * h + s)
            vx = F_h(f, h, (2 * r) * h + s)
            dx = F_h(f, h, (2 * r + 1) * h + s)
            ay = F_h(f, h, N - ((2 * r - 1) * h + s))
            vy = F_h(f, h, N - ((2 * r) * h + s))
            dy = F_h(f, h, N - ((2 * r + 1) * h + s))
            det = ((ax - dx) * (4 * vy + ay + dy) - (ay - dy) * (4 * vx + ax + dx)) / 16.0
            layer_sum += det
        total += layer_sum
    return total / (2.0 * h)

def D_bar_fourier(f, N, h, M_fft=2048):
    # Exact trapezoidal rule on M_fft points (exact since degree < M_fft!)
    s = 0.0
    for k in range(1, M_fft):
        alpha = k / M_fft
        # f_hat(alpha) = sum_{n=1}^{N+4h} f(n) e(n alpha)
        fh = 0j
        for n in range(1, len(f)):
            fh += f[n] * cmath.exp(2j * math.pi * n * alpha)
        val = (fh * fh * cmath.exp(-2j * math.pi * N * alpha)).imag
        s_pi = math.sin(math.pi * alpha)
        s_h = math.sin(math.pi * h * alpha)
        s_2h = math.sin(2.0 * math.pi * h * alpha)
        c_2h = math.cos(2.0 * math.pi * h * alpha)
        W = (s_h**4) * s_2h * (2.0 + c_2h) / (4.0 * (h**3) * (s_pi**4))
        s += -val * W
    return s / M_fft

if __name__ == "__main__":
    X = 64
    N = 100
    f = make_f(N + 4 * X)
    # Zero out beyond N so f is supported on [1, N]
    for i in range(N + 1, len(f)):
        f[i] = 0.0
    print(f"Testing exact identities at X={X}, N={N}:")
    sum_layers = 0.0
    for h in [1, 2, 4, 8, 16, 32]:
        v_phys = D_bar_physical(f, N, h)
        v_savg = D_bar_shift_avg(f, N, h)
        v_four = D_bar_fourier(f, N, h, M_fft=1024)
        sum_layers += v_phys
        print(f"h={h:2d}: phys={v_phys:12.6f}, shift_avg={v_savg:12.6f}, fourier={v_four:12.6f}, err_savg={abs(v_phys-v_savg):.2e}, err_four={abs(v_phys-v_four):.2e}")
    # Check full S(N)
    S_N = sum(f[a] * f[b] for a in range(1, N + 1) for b in range(1, N - a + 1))
    diag = 0.5 * sum(f[i] * f[N - i] for i in range(1, N))
    # Root A_X averaged over s = 0..X-1
    A_X_avg = 0.0
    for s in range(X):
        r_vals = list(range(-3, 5))
        xs = [F_h(f, X, r * X + s) for r in r_vals]
        ys = [F_h(f, X, N - (r * X + s)) for r in r_vals]
        a_s = 0.0
        for i in range(len(r_vals)):
            a_s += 0.5 * xs[i] * ys[i]
            for j in range(i + 1, len(r_vals)):
                a_s += xs[i] * ys[j]
        A_X_avg += a_s
    A_X_avg /= X
    recon = diag + A_X_avg + sum_layers
    print(f"\nS(N)={S_N:.8f}, diag+A_X_avg+sum(D_bar)={recon:.8f}, total_err={abs(S_N - recon):.2e}")
