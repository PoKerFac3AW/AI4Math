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

def rg_flow_high_alpha():
    path = r"C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy"
    zeros = load_npy_1d_float64(path)
    # Use T = 4096 (t=12), zeros in (4096, 8192]
    T = 4096.0
    g = [z for z in zeros if T < z <= 2 * T]
    m = len(g)
    log2T = math.log(2 * T)
    print(f"=== RG Flow of E(a) and Excess Kurtosis (T={int(T)}, m={m}, log(2T)={log2T:.3f}) ===")
    print(f"{'alpha':>6} {'a=0.125 E':>10} {'a=0.25 E':>10} {'a=0.5 E':>10} {'a=1.0 E':>10} {'sum_log1+rho':>13} {'kurt(a=0.25)':>13} {'kurt(a=1.0)':>12}")
    # Evaluate by event sweep on u in [T-a, 2T] for exact 2nd & 4th moments of |Z_a(u)|!
    for alpha in [1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 10.0]:
        omega = alpha * log2T
        Es = {}
        Ks = {}
        for a in [0.125, 0.25, 0.5, 1.0]:
            # Event sweep: Z_a(u) changes at u = gamma (leaves) and u = gamma - a (enters)
            events = []
            for z in g:
                c = math.cos(omega * z)
                s = math.sin(omega * z)
                events.append((z - a, c, s))
                events.append((z, -c, -s))
            events.sort(key=lambda x: x[0])
            re = 0.0
            im = 0.0
            m2 = 0.0
            m4 = 0.0
            for idx in range(len(events) - 1):
                u0, dc, ds = events[idx]
                re += dc
                im += ds
                du = events[idx + 1][0] - u0
                if du > 0:
                    r2 = re * re + im * im
                    m2 += du * r2
                    m4 += du * r2 * r2
            # Normalize: E(a) = m2 / (m * a); for 4th moment, compare with Gaussian E[|Z|^4] = 2 (E[|Z|^2])^2
            # Note: over interval of length T, mean(|Z|^2) = m2 / T = (m*a/T)*E(a), mean(|Z|^4) = m4 / T
            # Ratio K_a = (m4 / T) / (m2 / T)^2  (for complex Gaussian, K = 2.0!)
            Ea = m2 / (m * a)
            mean2 = m2 / T
            mean4 = m4 / T
            Ka = mean4 / (mean2 * mean2) if mean2 > 0 else 0.0
            Es[a] = Ea
            Ks[a] = Ka
        log_amp = math.log(Es[1.0] / Es[0.125])
        print(f"{alpha:6.1f} {Es[0.125]:10.5f} {Es[0.25]:10.5f} {Es[0.5]:10.5f} {Es[1.0]:10.5f} {log_amp:13.6f} {Ks[0.25]:13.4f} {Ks[1.0]:12.4f}")

if __name__ == "__main__":
    rg_flow_high_alpha()
