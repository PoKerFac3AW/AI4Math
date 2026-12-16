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

def test_Ak_fluct():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    # Test for L0 = 10, 12, 14, 15 (summing shells t = 8..L0)
    print("=== Empirical Scaling of Theorem 10 Observable: sum_{k=1}^{L0-1} (A_k - bar_A_k)^2 ===")
    print(f"{'t_max':>6} {'L0':>4} {'sum(A-Abar)^2':>15} {'/L0^3':>10} {'/L0^4':>10} {'/L0^5':>10} {'max|A-Abar|/Abar':>18}")
    for t_max in [11, 12, 13, 14, 15]:
        L0 = t_max + 1
        bins = [0.0] * L0
        mean_bins = [0.0] * L0
        for t in range(8, t_max + 1):
            T = float(2**t)
            g = [z for z in zeros if T < z <= 2 * T]
            m = len(g)
            # Expected count of ordered pairs with gamma' - gamma in [k/L0, (k+1)/L0)
            # divided by T: (m/T) * (m/T) * (1/L0) * (1 - k/L0) approx
            dens = m / T
            for k in range(1, L0):
                # triangle weight (1 - (k+0.5)/L0)
                w = 1.0 - (k + 0.5) / L0
                mean_bins[k] += dens * dens * (1.0 / L0) * w
            for i in range(m):
                gi = g[i]
                for j in range(i + 1, m):
                    d = g[j] - gi
                    if d >= 1.0:
                        break
                    k = int(d * L0)
                    if 1 <= k < L0:
                        bins[k] += (1.0 - d) / T
        # Exclude k=0 (diagonal/microscopic) and compare k = 1..L0-1
        fluct_sq = sum((bins[k] - mean_bins[k])**2 for k in range(1, L0))
        max_rel = max(abs(bins[k] - mean_bins[k]) / mean_bins[k] for k in range(1, L0) if mean_bins[k] > 0)
        print(f"{t_max:6d} {L0:4d} {fluct_sq:15.5f} {fluct_sq/L0**3:10.5f} {fluct_sq/L0**4:10.6f} {fluct_sq/L0**5:10.7f} {max_rel:18.4f}")

if __name__ == "__main__":
    test_Ak_fluct()
