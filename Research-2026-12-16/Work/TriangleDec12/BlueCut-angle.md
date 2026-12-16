# A signed positive-ordinate angular sector down to s ≍ N^(2/3)/log N

Analytic result under RH; not Lean-checked. This is a **single smooth sector**, not all the sectors put together. Use the explicit-formula L² block estimates in BlueCut-zeros.md §1–2 and the elementary sieve construction in BlueCut-high.md §1. No pair-correlation conjecture and no pointwise RH bound for ψ are required.

## Statement

Let X=N+1, H=⌊log N⌋+1, D P=[P(X)−P(X−H)]/H. Put
  w=N^(−1/3)log N,   T*=wN/log²N=N^(2/3)/log N.
Choose θ∈[1/3,2/3], any fixed smooth W supported on [−1,1], and V(u)=W((u−θ)/w), so its support lies inside [1/4,3/4] for large N. Let χ be smooth, even, equal to one on [−1,1] and zero outside [−2,2]. Count zeros with multiplicities and put ρ=1/2+iγ, s=γ+γ′, B_{ρ,ρ′}(x)=Γ(ρ)Γ(ρ′)x^(2+is)/Γ(2+ρ+ρ′). Then
  | Σ_{γ,γ′>0} (1−χ(s/T*)) V(γ/s) D B_{ρ,ρ′} | ≪_{W,χ} N log²N.      (1)
The estimate is uniform in θ. At the lowest retained frequency w√T*=√log N. A sum of ~1/w such estimates would lose the improvement, so (1) does not lower the threshold globally.

## A. Arithmetic angular localization

For locally integrable functions in this argument write
  G_V(x)=∫₀ˣ V(t/x) g(t)g(x−t)dt,
  q_G(v)=G_V(x)/x²,   p_G(v)=(2+∂_v)q_G(v)=G_V′(x)/x,   x=exp v.
Write F_V for g=f=ψ−id and P_V for g=Z, the sum over both signs from BlueCut-zeros.md. For y≈N we show
  |p_F(log y₁)−p_F(log y₂)| ≪ w(N|log y₁−log y₂|+log N)               (2)
for y₁,y₂ in a fixed comparable interval about N, using a consistent one-sided representative at jumps.

Indeed put V₁(u)=V(u), V₂(u)=V(1−u). Differentiating
  q_F(log y)=y⁻¹∫₀¹ V(u) f(yu)f(y(1−u))du
gives
  p_F(log y)= q_F(log y)
    + Σ_{i=1,2} [ Σ_a Λ(a) a y⁻² V_i(a/y) f(y−a)
                      −∫₀¹ u V_i(u) f(y(1−u)) du ].                  (3)
One can verify the formula on every open unit interval by splitting the integrals at integer discontinuities. F_V and q_F are continuous, as are the integral terms in (3). The jump at m is exactly
  (1/m) Σ_{a+b=m} Λ(a)Λ(b) V(a/m);
the factors a/m and b/m from the two terms sum to 1. In absolute value the jump is O(w S(m)) for m≈N by the Selberg calculation in BlueCut-high.md restricted to an interval of a of length 2wm. Specifically, replace m g(d) by the interval length times g(d); the CRT error O(ν(d)) is unchanged, z=m^(1/12), and the total error in weighted count O(√m log³m) is o(wm). Thus the total jump variation is bounded by (2) using the short-interval sum of S.

Here is a separate check on the absolutely continuous density with respect to log y, which must not cost 1/w. We have ∥f∥₂,(0,4N)≪N (enlarge 4 to any fixed constant), |f(t)|≪N for t≪N, and
  Σ_{a: a/y in supp V_i or supp V_i′} |f(y−a)|² ≪ N².
For the last assertion the sampling points have spacing one, and on each unit interval f is affine of slope −1; either endpoint convention is bounded by twice the relevant interval mean square plus 2. The number of terms is O(wN). Also Σ Λ(a) over each such interval is O(wN): for instance use the elementary estimate |f(t)|≪N^(2/3) at t≈N. To see it, ψ is nondecreasing; a positive f(t)=A stays ≥A/2 on [t,t+A/2], and a negative f(t)=−A stays ≤−A/2 on [t−A/2,t]. The L² bound and Chebyshev then give A³≪N². Since wN=N^(2/3)log N this suffices.

It follows from (3) that |q_F|≪1 and |p_F|≪1+wN, so |∂_v q_F|≪wN. When ∂_v differentiates f(y−a) off the jumps in the sum, the cost is O(Σ Λ(a))≪wN. When it hits the coefficient, Cauchy and the sample bound give at most
  C (log N)/(N w) · √(wN) · N = C √(N/w) log N ≪ wN.
For the integral term change variables t=y(1−u) first; the differentiated kernel is bounded by O(1/(Nw)) on a set of length O(wN), hence the cost is O(√(N/w)). This proves (2), with all center terms included.

For the explicit formula, Z=−f+c+r on t≈N where c is constant and r(t)=−(1/2)log(1−t⁻²). Both arguments in P_V lie in this region. In the cross terms with f, write f(t) as the fixed-side factor (reverse the integration variable if needed). After differentiating the other factors, |∂_y V_i(t/y)|≪1/(wN) on length O(wN) and |r′(y−t)|≪N⁻³. Thus |p_P−p_F|≪1 locally by |f|≪N; no logarithmic derivative of f occurs. Globally |q_P|≪1 follows from ∥Z∥₂,(0,y)≪y.

## B. Logarithmic spectral projection

Let φ(ξ)=χ(ξ/2)−χ(ξ) for ξ>0 and 0 otherwise. For a band T≥T* let K_T have Fourier transform φ(ξ/T) in the convention of BlueCut-high.md, and put
  P_{V,T}(x)=x²(K_T*q_P)(log x).
Then for X−H≤x≤X,
  |P_{V,T}′(x)| ≪ N [ w(N/T+log N)+1 ],
  |P_{V,T}(x)|  ≪ N²/T [ w(N/T+log N)+1 ].                         (4)
For the first estimate use (2) and the local remainder bound, as ∫K_T=0, ∥K_T∥₁≪1, ∥vK_T(v)∥₁≪1/T. The second follows the same way by replacing K_T with the kernel J_T of φ(ξ/T)/(2+iξ), so J_T*(2+∂)q_P=K_T*q_P. This kernel has mean zero, ∥J_T∥₁≪1/T and ∥vJ_T(v)∥₁≪1/T², since Tφ(η)/(2+iTη) is uniformly smooth on a fixed compact set disjoint from zero. In both arguments localize kernels to |v|≤1 using a smooth cutoff equal to one on |v|≤1/2; their removed tails and first derivatives have L¹ norm O_A(T^−A). Put derivatives on the removed kernels and use the global boundedness of q_P, so no assumption on remote values of p_P is used. The truncated means are O_A(T^−A).

For T=2^l T*, l≥0, sum the derivative bound up to N and the endpoint bound divided by H above N. The cost divided by N is
  O( wN/T* + (w log N + 1)log N + (w+w log N+1)/H ) ≪ log² N.          (5)

## C. Restoring the angular factor on zeros

Expansion of q_P at frequency s has the pair coefficient
  C_V=(ρρ′)⁻¹ ∫₀¹ V(u) [u(1−u)]^(1/2) exp(iγ log u+iγ′log(1−u))du.
For the unweighted integral C₁=Γ(ρ)Γ(ρ′)/Γ(2+ρ+ρ′). L² convergence of the dyadic expansions and the bound |V|≪1 give uniform convergence in the two block indices after normalization by x²; hence log-frequency filtering may first be done block by block. In a fixed projected band the absolute error estimates below then allow regrouping. We will estimate C_V−V(γ/s)C₁. The support of φ enforces T≤s≤4T. Applying D to x^(2+is) costs O(NT).

**Near the sector**, |r−θ|≤2w with r=γ/s. Both ordinates are positive and comparable to T. The number of ordered pairs in this case is O(wT²log²T): for each γ, the other ordinate is restricted to an interval of length O(wT), and we use the unit-interval zero count. Put ϕ(u)=r log u+(1−r)log(1−u), h(u)=(V(u)−V(r))/(u−r), extended by continuity. Since ϕ′=(r−u)/(u(1−u)), one integration by parts in the difference of the two integrals leaves amplitude
  ±(is)⁻¹ ([u(1−u)]^(3/2)h(u))′.
There is no boundary term. The new amplitude without s⁻¹ has sup norm plus total variation O(w⁻²). Indeed ∥h∥∞≪w⁻¹, ∥h′∥∞≪w⁻², and
  ∥h″∥₁ ≤ ∫₀¹ τ² ∫₀¹ |V‴(r+τ(u−r))| du dτ ≤ ∥V‴∥₁/2 ≪ w⁻².
The second derivative of [u(1−u)]^(3/2) is integrable. As |ϕ″|≥1, the second derivative van der Corput bound with a bounded-variation amplitude gives an integral error O(T^(−3/2)w⁻²), before the factor 1/(ρρ′). The contribution after D, divided by N, is therefore O(log²T/(w√T)).

**Away from the sector, but both ordinates positive and comparable:** for r∈[1/8,7/8] and |r−θ|≈d≥2w, V(r)=0. Group d dyadically using d≤|r−θ|<2d. On the support of V, |ϕ′|≳d. Two integrations by parts give integral O(w(Twd)^−2), since derivatives of the reciprocal phase factor cost at most O(1/d) extra per derivative and d≥w. There are O(dT²log²T) pairs. Including the factors 1/(ρρ′) and D and summing these d gives, after division by N, O(log²T/(Tw²)).

**All other pairs**, including opposite signs: r∉[1/8,7/8]. Put M=max(T,|γ|,|γ′|). On the support of V the original phase derivative has size ≳M and all higher derivatives are O_j(M). Four integrations by parts give integral O(w(wM)^−4). In a dyadic M shell the sum of 1/|ρρ′| is ≪log⁴(2M) even without restricting s (by the local zero count). The cost divided by N, summed over M≥T, is O(Tw(wT)^−4 log⁴(2T)).

These errors sum over dyadic T≥T* to O(log²N), since w√T*=√log N and the denominators grow geometrically. Combining with (5) and telescoping Σ φ(s/(2^l T*))=1−χ(s/T*) for s>0 proves (1). Only positive-positive pairs remain because V(r) vanishes for opposite signs at positive s. No replacement of a sharp sector by a smooth one is implicit.
