import math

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

def wavelet_layers(f, m, H):
    lo = m - 4 * H
    hi = 4 * H
    lim = len(f) - 1
    x = [f[a] if 0 <= a <= lim else 0.0 for a in range(lo, hi + 1)]
    y = [f[m - a] if 0 <= m - a <= lim else 0.0 for a in range(lo, hi + 1)]
    h = 1
    layers = []
    while h < H:
        if lo % 2:
            x = [0.0] + x
            y = [0.0] + y
            lo -= 1
        if len(x) % 2 == 0:
            x.append(0.0)
            y.append(0.0)
        nlen = (len(x) + 1) // 2
        nx = [0.0] * nlen
        ny = [0.0] * nlen
        det = [0.0] * nlen
        r_start = lo // 2
        pos = [2 * (r_start + k) * h for k in range(nlen)]
        for k in range(nlen):
            lx = x[2 * k - 1] if k > 0 else 0.0
            cx = x[2 * k]
            rx = x[2 * k + 1] if 2 * k + 1 < len(x) else 0.0
            ly = y[2 * k - 1] if k > 0 else 0.0
            cy = y[2 * k]
            ry = y[2 * k + 1] if 2 * k + 1 < len(y) else 0.0
            ax, bx = lx - rx, 4.0 * cx + lx + rx
            ay, by = ly - ry, 4.0 * cy + ly + ry
            det[k] = (ax * by - ay * bx) / 16.0
            nx[k] = cx + 0.5 * (lx + rx)
            ny[k] = cy + 0.5 * (ly + ry)
        layers.append((h, pos, det))
        x, y = nx, ny
        lo //= 2
        h *= 2
    return layers

def analyze_center(f, X, n, label):
    L = math.log(2 * X)
    layers = wavelet_layers(f, n, X)
    print(f"\n=== {label}: X={X} (2^{int(round(math.log2(X)))}), n={n}, L={L:.3f} ===")
    print(f"{'h':>6} {'mid':>3} {'M_h/X':>8} {'S_h/X':>9} {'|S|/M':>7} {'pair2/M':>8} {'pair4/M':>8} {'sym_pair/M':>10} {'end10%/M':>9}")
    for h, pos, det in layers:
        mid = int(L**2 < h < X * math.exp(-L**(2/3)))
        M_h = sum(abs(d) for d in det)
        S_h = sum(det)
        if M_h == 0:
            continue
        p2 = sum(abs(det[k] + (det[k+1] if k+1 < len(det) else 0.0)) for k in range(0, len(det), 2)) / M_h
        p4 = sum(abs(sum(det[k:k+4])) for k in range(0, len(det), 4)) / M_h
        pos_map = {p: d for p, d in zip(pos, det) if d != 0.0}
        step = 2 * h
        sym_sum = 0.0
        used = set()
        for p, d in pos_map.items():
            if p in used:
                continue
            q = int(round((n - p) / step)) * step
            if q != p and q in pos_map and q not in used:
                sym_sum += abs(d + pos_map[q])
                used.add(p)
                used.add(q)
            else:
                sym_sum += abs(d)
                used.add(p)
        sym_ratio = sym_sum / M_h
        near_end = sum(abs(d) for p, d in zip(pos, det) if p < 0.1 * n or p > 0.9 * n) / M_h
        if mid or h in (1, 2, 16, 64, 256, 512, 1024, 2048, 4096):
            print(f"{h:6d} {mid:3d} {M_h/X:8.4f} {S_h/X:9.5f} {abs(S_h)/M_h:7.4f} {p2:8.4f} {p4:8.4f} {sym_ratio:10.4f} {near_end:9.4f}")

if __name__ == "__main__":
    X = 2**17
    f = make_f(4 * X)
    analyze_center(f, X, 240239, "PEAK_17")
    analyze_center(f, X, 254532, "MIDDLE_PEAK_17")
    analyze_center(f, X, 131072, "POWER_OF_2_17")
