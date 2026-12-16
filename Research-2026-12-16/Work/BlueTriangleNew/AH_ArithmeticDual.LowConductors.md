# Arithmetic dual VII — all nonprincipal polylogarithmic conductors disappear

**Paper theorem.** Use the actual smooth averaged Vaughan bΛ × bΛ of NearFull and the interpolation of FullEquality. The first two Poisson modes and the progression are those of Axes and Reciprocity. In the resulting exact phase e(−hv N⁻¹/M) expand on the unit group of M in characters of N. For any fixed B,J>0 the combined contribution of **all nonprincipal characters of conductor q≤(log T)^B** is O_{B,J,δ}((log T)^−J), without AH, RH, GRH or a prime-pair conjecture. No upper bound on M,N beyond the original polynomial ranges. No sharp postselection on the four-frequency n,m is allowed. Both axes and the double zero belong exclusively to the principal character.

## 1. Joint smooth kernel before taking characters

Use L=log T, D=kB₀, E=lA with A=pac, B₀=ra'c', g=(D,E), M=D/g, N=E/g. Here B₀ is the integer from Axes, not the exponent B. Work first at positive height t≈τ, T^.8≪τ≪T^1.01. Use a fixed smooth dyadic partition on the integer labels and real variables; write x≈X, x'≈X', y≈Y, y'≈Y'. The signs μ(a)μ(c)μ(a')μ(c') are kept outside all differentiations. The original smooth weights include the normalized log factors, not unnormalized powers of T. Keep the first two smooth stationary cutoffs z=2πkx/t and z'=2πlx'/t in (1/2,2), so kX,lX'≈τ. No cutoff is imposed yet on the frequencies of y,y'. Define ψ as in Reciprocity:

    ψ(h,v)=M⁻¹∫P(y,(Ny+h)/M)e(−vy/M)dy,

where P includes x,x',t integration. Blocks with MY' and NY not comparable by sufficiently large fixed factors are negligible to arbitrary powers, including after the projections below. For the others set

    H=NY/τ,   V=M/Y,   HV=MN/τ,   w_τ=(τ/T) min((τ/T)^12,(τ/T)^−20).

With g held fixed, for all fixed ordinary orders i,j and scaled derivatives D_* in the outer real labels (in particular any one of l,p,a,c), and any R,

    |D_* H^i V^j ∂_h^i ∂_v^j ψ(h,v)|
      ≪ w_τ/(DN) · (1+|h|/H+|v|/V)^−R.                              (1)

The scales in derivative notation may equally be frozen at dyadic representatives. Constants depend on δ and finitely many smooth derivatives. Here and below the discrete gcd is fixed **before** differentiating; any arithmetic selectors are separated from the kernel.

Proof of (1): in z,z' the two-phase exponent in radians is
    t[log(My'/(Ny)) + (z−1−log z) − (z'−1−log z')].
The smooth z,z' integrals after removing the first log have size O(1/t) including a fixed number of scaled t derivatives. To see the derivative assertion, change both phases to signed quadratics near 1 as in FullEquality; Fourier inversion gives a constant times t^−1 times the Fourier amplitude integrated against exp(i quadratic/t), whose scaled derivatives cost only polynomial Fourier moments. Away from the critical points integrate by parts. The Jacobian cancels this 1/t, leaving 1/√(AB₀kl yy'). After substitution y'=(Ny+h)/M the log is log(1+h/(Ny)). At fixed dyadic y, its t phase has size comparable to |h|/H; its scaled outer derivatives cost O(1+|h|/H), and H∂_h costs O(1) on that support. First integrate by parts in t/τ for arbitrary decay in |h|/H, allowing any fixed derivatives in y/Y. Then integrate by parts in y/Y against e(−vy/M); the y-derivatives of the first phase are absorbed by taking more t integrations. The remaining factor is
    Y/(M√(AB₀kl YY')) ≍ 1/(gMN)=1/(DN).
For noncomparable blocks the log is bounded away from zero; repeated t integration gives arbitrary powers of τ^−1, with any fixed polynomial losses in the other labels and enough v decay to sum. Negative height is identical with reversed signs. All dyadic splits number O(L^C), and all nonzero labels are ≤T^C for a fixed C. These statements also cover real-variable dyadic scales down to T^−.01.

## 2. Exact imprimitive expansion and sublattice bound

For (N,M)=1 the character coefficient of χ(N) in e(−hv N⁻¹/M) is

    cχ(hv)=φ(M)^−1 Σ_{u mod M,(u,M)=1} χ(u)e(−hv u/M).

Let χ be induced from a nonprincipal primitive χ* mod q, M=q b. Expanding the coprimality with b and using the primitive Gauss sum yields

    cχ(hv)=τ(χ*)/φ(M) Σ_{d|b} μ(d)χ*(d) D₁ 1_{D₁|hv}
                                  conjugate χ*(−hv/D₁),             (2)
    D₁=b/d,      |τ(χ*)|=√q.

Indeed set u=d u₁, sum u₁ modulo qD₁ and first sum its D₁ lifts of each class mod q. Formula (2) also gives zero on hv=0. To split D₁|hv exactly, put a₁=(|h|,D₁), b₁=D₁/a₁. Then h=a₁x, v=b₁y, (x,b₁)=1. Expand this last condition by e₁|b₁ to obtain h=a₁ e₁ X₁, v=b₁ Y₁. The conjugate primitive factor is now a constant of modulus ≤1 times conjugate χ*(X₁) conjugate χ*(Y₁). The new X₁,Y₁ are signed integers. This extra e₁ must not be omitted.

For arbitrary positive steps R₁,R₂ and any fixed allowed outer derivatives, two partial summations using bounded partial sums of χ* give

    |Σ_{x,y∈ℤ} conjugate χ*(x) conjugate χ*(y) D_*ψ(R₁x,R₂y)|
       ≪ q² w_τ/(DN).

Indeed the L¹ norm of the mixed derivative is invariant under both coordinate dilations, by (1). In particular no factor HV survives. The absolute estimate on the same sum is ≪ [HV/(R₁R₂)] w_τ/(DN), by decay and exclusion of x=0,y=0; this remains valid for arbitrarily sparse sublattices. Thus, writing d₂ for divisor count and Fχ=Σ_{h,v} cχ(hv)ψ(h,v), we have

    |D_* Fχ| ≪ d₂(M)^C q^(5/2) w_τ/(DN) · min(1,N/τ).                (3)

For the first bound use D₁/φ(M)≤M/φ(M)≤d₂(M); for the second use R₁R₂=D₁e₁ and HV/φ(M)≤d₂(M)N/τ. Summation of the divisor choices costs only fixed divisor powers. Neither M nor its local divisors vary in these differentiations.

## 3. Restoring the signed outer labels

Fix D=kra'c' and g|D. There are ≤d₄(D) outer factorizations. The part N≤T^.4 is negligible by (3), since τ≫T^.8. One may insert smooth cutoffs here. Indeed E=l p a c=gN has at most d₄(g)d₄(N) factorizations, and summing fixed divisor powers with weights 1/D,1/N up to T^C costs at most powers of L. Here d_j is the ordered j-fold divisor function; the elementary inequalities d_j(uv)≤d_j(u)d_j(v), d_j(n)≤d₂(n)^(j−1) and d₂(n)^r≤d_{2^r}(n) suffice (the last follows prime-power-wise by induction via convolution). There are O(L^(2B)) primitive characters in the specified conductor range, each inducing at most one character on M.

For N≫T^.4, split z=(l,p,a,c) uniquely by g₁=g, d_i=(z_i,g_i), g_{i+1}=g_i/d_i, z_i=d_i w_i. Then ∏d_i=g, ∏w_i=N, (w_i,g_{i+1}M)=1. Conversely these constraints give exactly this gcd decomposition. At a Möbius label also require (w_i,d_i)=1 and factor μ(z_i)=μ(d_i)μ(w_i), discarding nonsquarefree d_i. For p, either d_i=p and w_i=1, or d_i=1 and w_i is prime. The remaining χ(N) factors as ∏χ*(w_i). Dyadically partition w_i and pick one of length S≥T^.09. This decision can be made from the dyadic scales alone. The coprimality modulus R of that variable is at most T^C and fixed independently of it.

For each of the possible long labels we have, on any subinterval of [S,2S] and every A₁>0,

    Σ_{w in interval,(w,R)=1} χ*(w) c(w) ≪_{A₁,B} S L^(−A₁),          (4)

where c(w)=1, prime indicator, or μ(w). For 1 use inclusion-exclusion and O(q) partial sums with d₂(R)=T^o(1). For primes use classical Siegel–Walfisz and partial summation; at most O(log R) primes are removed. For μ without R use the twisted Möbius Siegel–Walfisz estimate. To add R, write the coprime restriction as convolution of μχ* with χ* supported on integers whose prime factors divide R. For that auxiliary integer d≤√S the inner twisted sum has length comparable to S/d and the reciprocal sum of the d's is ≪L^C. For d>√S the reciprocal sum is ≪ S^(−1/(2 log log T)) times ∏_{p|R}(1−p^(−1+1/log log T))^−1 ≪ S^(−1/(2 log log T)) L^C. For the last inequality one may bound small p≤L² by a constant multiple of their reciprocal in the logarithm, and use O(L) prime factors for the larger p. These estimates prove (4).

By (3), one integration by parts in that long variable saves arbitrary powers of L against its trivial length. All support cutoffs here are smooth on their scales; if using a sharp dyadic interval apply (4) to partial sums. In particular μ and primality were not differentiated. The other variables with reciprocal weights contribute O(L^C), as do ∑_{g|D}d₄(g), the divisor powers and the count of small characters after the harmonic D sum. The factor w_τ is summable on dyadic heights. Taking A₁ large enough proves the theorem.

## 4. Accounting and inputs

The three unit-group projections are principal, nonprincipal q≤L^B, and q>L^B. Orthogonality is applied before any postselection on h,v. At hv=0 the character expansion is the constant one, so both complete axes and their overlap are in the principal sector, counted as H+V−Z exactly once in the notation of Reciprocity. This result does not assert that either the principal sector or the large conductor sector is negligible. It concerns the original signed bΛ × bΛ expression; any conversion to the prime statistic retains the separate assumptions of NearFull.

Reference inspected: Google DeepMind formal-papers, commit 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275, PaperLib/NumberTheory/MoebiusAsymptotics/SiegelWalfisz.lean, theorem exists_moebiusTwistSum_exp_bound. Classical Siegel–Walfisz for primes and the primitive Gauss sum identity are the other standard analytic inputs. This is a paper argument, not a Lean compilation.

