import math, cmath

def make_f(N):
    f = [-1.0] * (N + 1)
    f[0] = 0.0
    comp = bytearray(N + 1)
    for n in range(2, N + 1):
        if comp[n]:
            continue
        for m in range(2 * n, N + 1, n):
            comp[m] = 1
        q = n
        lp = math.log(n)
        while q <= N:
            f[q] += lp
            q *= n
    return f

def fft_radix2(a):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            half = length // 2
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return a

def hankel_modes_fast(f, N):
    # n = N - 1, M = 2*n + 1 = 2*N - 1.
    # For N = 2^p + 1, M = 2^{p+1} + 1 (not power of 2), so use Bluestein or direct for N=512, 1024, 2048.
    # Even simpler: for N = 512, 1024, direct O(N^2) in Python takes ~0.1s!
    # Wait: let's do N = 256, 512, 1024, 2048? For 1024, 10^6 ops = 0.2s.
    n = N - 1
    M = 2 * n + 1
    norm = math.sqrt(4.0 / M)
    # Use cosine recurrence for speed: cos((2k-1)*pi*(i+0.5)/M)
    cs = [0.0] * n
    lams = [0.0] * n
    for k in range(1, n + 1):
        th = (2 * k - 1) * math.pi / M
        lams[k - 1] = ((-1) ** (k - 1)) / (2.0 * math.sin(th / 2.0))
        # Recurrence in i: c_i = cos(th*(i+0.5))
        c_prev = math.cos(-0.5 * th)
        c_curr = math.cos(0.5 * th)
        two_cos = 2.0 * math.cos(th)
        s = f[1] * c_curr
        for i in range(1, n):
            c_next = two_cos * c_curr - c_prev
            s += f[i + 1] * c_next
            c_prev, c_curr = c_curr, c_next
        cs[k - 1] = norm * s
    return lams, cs

def report_dyadic_bands(N, label):
    f = make_f(N)
    lams, cs = hankel_modes_fast(f, N)
    n = N - 1
    S_total = sum(l * c * c for l, c in zip(lams, cs))
    E_total = sum(abs(l) * c * c for l, c in zip(lams, cs))
    print(f"\n=== {label}: N={N}, S(N)/N={S_total/N:.5f}, |M|_energy/N={E_total/N:.5f}, cancel={100*(1-abs(S_total)/E_total):.2f}% ===")
    print(f"{'k_band':>12} {'signed/N':>10} {'energy/N':>10} {'|S|/E':>8} {'sum_odd_c2/N':>13} {'sum_even_c2/N':>14}")
    k0 = 1
    while k0 <= n:
        k1 = min(n, 2 * k0 - 1)
        sb = sum(lams[k - 1] * cs[k - 1] ** 2 for k in range(k0, k1 + 1))
        eb = sum(abs(lams[k - 1]) * cs[k - 1] ** 2 for k in range(k0, k1 + 1))
        so = sum(cs[k - 1] ** 2 for k in range(k0, k1 + 1) if k % 2 == 1)
        se = sum(cs[k - 1] ** 2 for k in range(k0, k1 + 1) if k % 2 == 0)
        print(f"[{k0:4d},{k1:4d}] {sb/N:10.5f} {eb/N:10.5f} {abs(sb)/eb if eb else 0:8.4f} {so/N:13.5f} {se/N:14.5f}")
        k0 *= 2

if __name__ == "__main__":
    report_dyadic_bands(512, "PRIMES_512")
    report_dyadic_bands(1024, "PRIMES_1024")
    report_dyadic_bands(1020, "PRIMES_1020_HIGHLY_COMPOSITE")
