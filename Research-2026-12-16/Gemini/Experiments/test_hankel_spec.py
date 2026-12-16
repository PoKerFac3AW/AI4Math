import math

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

def verify_T_N(N=64):
    # Matrix T_N(a, b) = 1 if a + b <= N+1 (1-indexed a,b in 1..N)
    # Wait: our triangle sum is a,b >= 1, a+b <= N, which is (N-1)x(N-1) matrix M(a,b) = 1_{a+b <= N}
    # Let n = N - 1, indices i, j in 0..n-1 corresponding to a=i+1, b=j+1, condition i+j <= n-1.
    n = N - 1
    # Check exact eigenvectors & eigenvalues of M(i, j) = 1_{i + j <= n - 1}
    # Claim: theta_k = (2*k - 1)*pi / (2*n + 1) for k = 1..n
    # v_k(i) = sqrt(4 / (2*n + 1)) * cos(theta_k * (i + 1/2))? Let's test!
    max_eig_err = 0.0
    max_ortho_err = 0.0
    norm_factor = math.sqrt(4.0 / (2 * n + 1))
    vecs = []
    lams = []
    for k in range(1, n + 1):
        th = (2 * k - 1) * math.pi / (2 * n + 1)
        # Try sin(th * (n - i)) or cos(th * (i + 1/2))
        v = [norm_factor * math.cos(th * (i + 0.5)) for i in range(n)]
        # Compute M v: (M v)_i = sum_{j=0}^{n-1-i} v_j
        # Exact sum_{j=0}^{m-1} cos(th*(j+1/2)) = sin(m*th) / (2*sin(th/2))
        # With m = n - i: sin((n - i)*th) = sin((2n+1)/2 * th - (i+1/2)*th)
        # Since (2n+1)/2 * th = (2k-1)*pi/2, sin((2k-1)*pi/2 - x) = (-1)^(k-1) * cos(x)!!
        lam = ((-1) ** (k - 1)) / (2.0 * math.sin(th / 2.0))
        mv = [sum(v[: n - i]) for i in range(n)]
        err = max(abs(mv[i] - lam * v[i]) for i in range(n))
        max_eig_err = max(max_eig_err, err)
        vecs.append(v)
        lams.append(lam)
    # Check orthonormality
    for k in range(min(n, 10)):
        for l in range(min(n, 10)):
            ip = sum(vecs[k][i] * vecs[l][i] for i in range(n))
            max_ortho_err = max(max_ortho_err, abs(ip - (1.0 if k == l else 0.0)))

    # Verify exact S(N) reconstruction!
    f = make_f(N)
    fv = [f[i + 1] for i in range(n)]
    S_direct = sum(fv[i] * sum(fv[: n - i]) for i in range(n))
    cs = [sum(fv[i] * vecs[k][i] for i in range(n)) for k in range(n)]
    S_spec = sum(lams[k] * cs[k] * cs[k] for k in range(n))
    print(f"N={N} (n={n}): max_eig_err={max_eig_err:.2e}, max_ortho_err={max_ortho_err:.2e}")
    print(f"S_direct={S_direct:.8f}, S_spec={S_spec:.8f}, err={abs(S_direct - S_spec):.2e}")

    # Check paired alternating sum!
    pair_diff = 0.0
    pair_gap = 0.0
    abs_energy = 0.0
    for m in range(n // 2):
        l1, l2 = abs(lams[2 * m]), abs(lams[2 * m + 1])
        c1, c2 = cs[2 * m], cs[2 * m + 1]
        pair_diff += l1 * (c1 * c1 - c2 * c2)
        pair_gap += (l1 - l2) * (c2 * c2)
        abs_energy += l1 * c1 * c1 + l2 * c2 * c2
    if n % 2 == 1:
        pair_diff += abs(lams[-1]) * cs[-1] ** 2
        abs_energy += abs(lams[-1]) * cs[-1] ** 2
    print(f"pair_diff={pair_diff:.6f}, pair_gap={pair_gap:.6f}, sum={pair_diff+pair_gap:.6f}, abs_energy={abs_energy:.6f}")

if __name__ == "__main__":
    verify_T_N(64)
    verify_T_N(256)
