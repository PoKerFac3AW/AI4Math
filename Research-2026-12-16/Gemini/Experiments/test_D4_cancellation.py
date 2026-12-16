import math, struct, cmath

def load_zeros(path):
    with open(path, 'rb') as f:
        f.read(6)
        major, minor = struct.unpack('<BB', f.read(2))
        hlen = struct.unpack('<H' if major == 1 else '<I', f.read(2 if major == 1 else 4))[0]
        f.read(hlen)
        data = f.read()
    n = len(data) // 8
    return list(struct.unpack(f'<{n}d', data[:n*8]))

def D_poly(t):
    N = int(math.sqrt(t / (2.0 * math.pi)))
    return sum((n ** -0.5) * cmath.exp(-1j * t * math.log(n)) for n in range(1, N + 1))

zeros = load_zeros(r'C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy')
T = 20000.0
W = 10.0
win_zeros = [g for g in zeros if T <= g < T + 500.0]
by_m = {}
for g in win_zeros:
    by_m.setdefault(int((g - T) // W), []).append(g)

print(f"T={T}, W={W}, bins={len(by_m)}, mean zeros/bin={len(win_zeros)/len(by_m):.2f}")

for power in [1, 2, 4]:
    num_sum = 0.0
    den_sum = 0.0
    for m, gs in sorted(by_m.items()):
        ds = [D_poly(g) for g in gs]
        num_sum += abs(sum(d**power for d in ds))
        den_sum += sum(abs(d)**power for d in ds)
    print(f"Power {power}: sum|sum D^{power}| / sum(sum |D|^{power}) = {num_sum/den_sum:.4f}")

# Also compare unweighted phase (conj(D)/D)^k vs D^{2k}
for k in [1, 2]:
    u_sum = 0.0
    n_sum = 0.0
    for m, gs in sorted(by_m.items()):
        us = [(-D_poly(g).conjugate() / D_poly(g))**k for g in gs]
        u_sum += abs(sum(us))
        n_sum += len(us)
    print(f"Unweighted (-conj(D)/D)^{k}: sum|sum u| / sum N = {u_sum/n_sum:.4f} (random walk ~ {1/math.sqrt(len(win_zeros)/len(by_m)):.4f})")
