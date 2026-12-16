import math, struct

def load_npy_1d_float64(path):
    with open(path, "rb") as f:
        magic = f.read(6)
        assert magic == b"\x93NUMPY"
        major, minor = struct.unpack("<BB", f.read(2))
        hlen = struct.unpack("<H", f.read(2))[0] if major == 1 else struct.unpack("<I", f.read(4))[0]
        _ = f.read(hlen)
        data = f.read()
        n = len(data) // 8
        return struct.unpack(f"<{n}d", data)

def test_prime_dilation():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    T = 8192.0
    g = [z for z in zeros if T < z <= 2 * T]
    m = len(g)
    gaps = []
    for i in range(m):
        gi = g[i]
        for j in range(i + 1, m):
            d = g[j] - gi
            if d >= 1.0:
                break
            gaps.append(d)
    w_gaps = [2.0 * (1.0 - d) / m for d in gaps]

    def eval_E_minus_1(u):
        s = 0.0
        for d, w in zip(gaps, w_gaps):
            s += w * math.cos(u * d)
        return s

    # Sample 200 values of u in [50, 150]
    us = [50.0 + 0.5 * k for k in range(200)]
    base = [eval_E_minus_1(u) for u in us]
    mu0 = sum(base) / len(base)
    sd0 = math.sqrt(sum((x - mu0)**2 for x in base) / len(base))

    print(f"=== Multiplicative Dilation Autocorrelation Corr(E(X), E(pX)) at T={int(T)}, m={m} ===")
    print(f"{'shift':>8} {'log(s)':>8} {'corr(E(X),E(sX))':>18} {'theory_sinc_decay':>18}")
    for s_val in [1, 2, 3, 4, 5, 7, 11, 13, 19, 29, 53, 101]:
        shift = math.log(s_val)
        shifted = [eval_E_minus_1(u + shift) for u in us]
        mu1 = sum(shifted) / len(shifted)
        sd1 = math.sqrt(sum((x - mu1)**2 for x in shifted) / len(shifted))
        cov = sum((x - mu0) * (y - mu1) for x, y in zip(base, shifted)) / len(us)
        corr = cov / (sd0 * sd1) if sd0 * sd1 > 0 else 0.0
        # Theoretical autocorrelation of band-limited noise with triangle power spectrum (1-|d|)_+ on [-1,1]:
        # K(s) = int_0^1 (1-d)^2 cos(s*d) dd / int_0^1 (1-d)^2 dd
        # Note int_0^1 (1-d)^2 dd = 1/3
        if shift < 1e-12:
            th = 1.0
        else:
            # exact integral of (1-d)^2 cos(s d) from 0 to 1: 2*(s - sin(s))/s^3
            th = 3.0 * (2.0 * (shift - math.sin(shift)) / (shift**3))
        print(f"{s_val:8d} {shift:8.4f} {corr:18.4f} {th:18.4f}")

if __name__ == "__main__":
    test_prime_dilation()
