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

def test_pure_fluctuations():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    ts = list(range(9, 16))
    shells = {}
    for t in ts:
        T = float(2**t)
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
        shells[t] = (m, gaps)

    # Pure high-frequency u in [50, 250], 400 points
    us = [50.0 + 0.5 * k for k in range(400)]
    E_mat = {t: [] for t in ts}
    for t in ts:
        m, gaps = shells[t]
        w_gaps = [2.0 * (1.0 - d) / m for d in gaps]
        for u in us:
            s = 0.0
            for d, w in zip(gaps, w_gaps):
                s += w * math.cos(u * d)
            E_mat[t].append(s)

    stats = {}
    for t in ts:
        arr = E_mat[t]
        mu = sum(arr) / len(arr)
        sd = math.sqrt(sum((x - mu)**2 for x in arr) / len(arr))
        stats[t] = (mu, sd)

    print("=== Pure High-Freq Cross-Height Fluctuations (u = log X in [50, 250]) ===")
    print(f"{'t':>4} {'m':>6} {'mean':>10} {'std':>10} {'std*sqrt(T)':>12} {'max(E-1)':>10}")
    for t in ts:
        mu, sd = stats[t]
        T = 2**t
        print(f"{t:4d} {shells[t][0]:6d} {mu:10.6f} {sd:10.6f} {sd*math.sqrt(T):12.4f} {max(E_mat[t]):10.6f}")

    print("\nPairwise Pearson correlation corr(E_{t1}, E_{t2}) for u in [50, 250]:")
    print("     " + "".join(f"{t:7d}" for t in ts))
    for t1 in ts:
        row = f"t={t1:2d} "
        mu1, sd1 = stats[t1]
        a1 = E_mat[t1]
        for t2 in ts:
            mu2, sd2 = stats[t2]
            a2 = E_mat[t2]
            cov = sum((x - mu1) * (y - mu2) for x, y in zip(a1, a2)) / len(us)
            corr = cov / (sd1 * sd2) if sd1 > 0 and sd2 > 0 else 0.0
            row += f"{corr:7.3f}"
        print(row)

    # Multi-height sum RMS vs independent RMS
    sum_u = [sum((t + 1) * E_mat[t][k] for t in ts) for k in range(len(us))]
    sd_sum = math.sqrt(sum(x*x for x in sum_u) / len(sum_u))
    sd_indep = math.sqrt(sum(((t + 1) * stats[t][1])**2 for t in ts))
    print(f"\nMulti-height weighted sum: Actual RMS={sd_sum:.5f}, Indep RMS={sd_indep:.5f}, Ratio={sd_sum/sd_indep:.4f}")

if __name__ == "__main__":
    test_pure_fluctuations()
