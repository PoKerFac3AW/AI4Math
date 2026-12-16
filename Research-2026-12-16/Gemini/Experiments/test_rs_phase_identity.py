import math, struct, cmath

def load_zeros(path, limit=None):
    with open(path, 'rb') as f:
        magic = f.read(6)
        major, minor = struct.unpack('<BB', f.read(2))
        hlen = struct.unpack('<H' if major == 1 else '<I', f.read(2 if major == 1 else 4))[0]
        header = f.read(hlen).decode('latin1')
        data = f.read()
    n = len(data) // 8
    if limit:
        n = min(n, limit)
    return list(struct.unpack(f'<{n}d', data[:n*8]))

def riemann_siegel_theta(t):
    return (t/2.0)*math.log(t/(2.0*math.pi)) - t/2.0 - math.pi/8.0 + 1.0/(48.0*t)

def D_poly(t):
    N = int(math.sqrt(t / (2.0 * math.pi)))
    s = 0j
    for n in range(1, N + 1):
        s += (n ** -0.5) * cmath.exp(-1j * t * math.log(n))
    return s

zeros = load_zeros(r'C:\Users\56488\.gemini\antigravity\brain\8441ac09-4c22-47bf-ae49-d012093e7533\scratch\newtools\data\zeros_T100000.npy')
# Pick a window [T, T+200] around T = 5000
T = 5000.0
win_zeros = [g for g in zeros if T <= g < T + 200.0]
print(f"Loaded {len(zeros)} zeros; in [{T}, {T+200}): {len(win_zeros)} zeros")

# 1. Verify exact identity e^{2 i k theta(gamma)} = (-1)^k (conj(D(gamma))/D(gamma))^k
errs_k1 = []
errs_k2 = []
for g in win_zeros[:200]:
    th = riemann_siegel_theta(g)
    d = D_poly(g)
    u_true = cmath.exp(2j * th)
    u_rs = -d.conjugate() / d
    errs_k1.append(abs(u_true - u_rs))
    errs_k2.append(abs(u_true**2 - u_rs**2))

errs_k1.sort()
errs_k2.sort()
print(f"Identity error |e^(2i theta) + conj(D)/D|: median={errs_k1[100]:.4f}, p90={errs_k1[180]:.4f}")
print(f"Identity error |e^(4i theta) - (conj(D)/D)^2|: median={errs_k2[100]:.4f}, p90={errs_k2[180]:.4f}")

# 2. Compare unit-window energy E_true(k) vs E_RS(k) for k=1, 2, 3 across 200 unit windows [m, m+1)
by_m = {}
for g in win_zeros:
    m = int(g)
    by_m.setdefault(m, []).append(g)

for k in [1, 2, 3]:
    e_true_list = []
    e_rs_list = []
    corr_num = 0.0
    for m, gs in sorted(by_m.items()):
        X_m = (m / (2.0 * math.pi)) ** k
        z_true = sum(cmath.exp(1j * g * math.log(X_m)) for g in gs)
        # Note: e^{2 i k theta(g)} = e^{2ik theta(m)} * (m/(2pi))^{ik(g-m)}
        # So |sum (m/(2pi))^{ik g}| = |sum e^{2ik theta(g)}| = |sum (-conj(D)/D)^k|!
        z_rs = sum((-D_poly(g).conjugate() / D_poly(g)) ** k for g in gs)
        e_true_list.append(abs(z_true)**2)
        e_rs_list.append(abs(z_rs)**2)
    mean_N = len(win_zeros) / 200.0
    print(f"k={k} (alpha={k}): mean |Z_true|^2 / mean_N = {sum(e_true_list)/len(e_true_list)/mean_N:.4f}, "
          f"mean |Z_RS|^2 / mean_N = {sum(e_rs_list)/len(e_rs_list)/mean_N:.4f}")
