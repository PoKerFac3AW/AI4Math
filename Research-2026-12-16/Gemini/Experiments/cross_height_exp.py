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

def cross_height_experiment():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    # Precompute gaps < 1 for each dyadic shell t = 8..15 (T = 256..32768)
    ts = list(range(8, 16))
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

    # Sample 400 values of u = log X in [10, 50] (so X from e^10 to e^50, alpha from ~1 to ~6)
    us = [10.0 + 0.1 * k for k in range(400)]
    # Compute E_t(u) = E(1; e^u, 2^t) - 1 for each t and u
    E_mat = {t: [] for t in ts}
    for t in ts:
        m, gaps = shells[t]
        w_gaps = [2.0 * (1.0 - d) / m for d in gaps]
        for u in us:
            s = 0.0
            for d, w in zip(gaps, w_gaps):
                s += w * math.cos(u * d)
            E_mat[t].append(s)

    print("=== Cross-Height Correlation Matrix of (E(1; X, 2^t) - 1) over 400 log(X) in [10, 50] ===")
    # Compute mean, std, and pairwise Pearson correlations
    stats = {}
    for t in ts:
        arr = E_mat[t]
        mu = sum(arr) / len(arr)
        sd = math.sqrt(sum((x - mu)**2 for x in arr) / len(arr))
        stats[t] = (mu, sd)
    print(f"{'t':>4} {'m':>6} {'mean(E-1)':>11} {'std(E-1)':>10} {'max(E-1)':>10}")
    for t in ts:
        mu, sd = stats[t]
        mx = max(E_mat[t])
        print(f"{t:4d} {shells[t][0]:6d} {mu:11.6f} {sd:10.6f} {mx:10.6f}")

    print("\nPairwise Pearson correlation corr(E_{t1}, E_{t2}):")
    header = "     " + "".join(f"{t:7d}" for t in ts)
    print(header)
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

    # Check multi-height sum S(u) = sum_{t=8..15} (t+1) * (E_t(u)) vs sqrt(sum ((t+1)*sd_t)^2)
    sum_u = []
    for k in range(len(us)):
        s = sum((t + 1) * E_mat[t][k] for t in ts)
        sum_u.append(s)
    sd_sum = math.sqrt(sum(x*x for x in sum_u) / len(sum_u))
    sd_indep = math.sqrt(sum(((t + 1) * stats[t][1])**2 for t in ts))
    sd_coherent = sum((t + 1) * stats[t][1] for t in ts)
    print(f"\nMulti-height weighted sum over t=8..15:")
    print(f"Actual RMS={sd_sum:.5f}, Independent-heights RMS={sd_indep:.5f}, Coherent upper={sd_coherent:.5f}")
    print(f"Ratio Actual/Indep = {sd_sum/sd_indep:.4f}, max|sum_u| = {max(abs(x) for x in sum_u):.5f}")

if __name__ == "__main__":
    cross_height_experiment()
