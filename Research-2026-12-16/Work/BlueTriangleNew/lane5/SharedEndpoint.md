# Odd kernel versus all translated even windows

Paper diagnostic. This is a lower bound on what follows from the **window estimates alone**, not a counterexample to a statement about Λ. Use SeriesResidual.md and [Languasco–Zaccagnini, Theorem 2 (2)–(3)](https://arxiv.org/pdf/1606.00869).

## Exact simultaneous derivative

Extend θ evenly; let F(x)=∫ℝ θ(t)exp(−2πitx)dt and G(x)=∫_{|x|}^∞ uF(u)du. Both are even Schwartz functions. Put A=N/V_max and B=2N/V_min for the retained contiguous dyadic family. With P(x)=−π⁻¹∫₀^∞ θ(t)sin(2πtx)dt/t one has P′=−F and G′(x)=−xF(x). Hence, exactly,
  W(N+d)=P(d/A)−P(d/B)=∫_A^B G′(d/h) dh/h.
For Q(k)=R(k)−S(k)L(k), L(k)=2Ψ(k−1)−(k−1), its pairing over even k≤2N is
  −∂_a ∫_A^B ∑ Q(k) G((k−a)/h) dh  evaluated at a=N.
The endpoints A,B and summation set are held fixed in this derivative. The problem is the **same-center slope** of the integrated even windows, not their values. Since P tends to −1/2 at +∞ and P(0)=0, W(N+d)=−1/2+o(1) uniformly for N^(1/4)≤d≤√N; the negative side has the opposite sign.

## One simultaneous dual test

Take even integers N_j=2^(2^j) from a sufficiently large j onward. Set q(N_j+d)=−N_j log²(N_j)/d for even signed d with N_j^(1/4)≤|d|≤√N_j and zero elsewhere. Supports are disjoint. The **single** auxiliary sequence
  R̃(k)=k S(k)+2·1_{2|k}(L(k)−k)+q(k)
is zero on odd integers and nonnegative for large k since S(k)≥2C₂ on evens, L(k)−k=o(k) and q(k)=o(k). One can modify the finite initial segment. It retains the arithmetic template and genuine Ψ. For every integer M≥2, 1≤H≤M, it satisfies the two quoted inequalities with R̃ in place of R: O(M log²(2M/H)) on full exponential tents and O(M log²(2M) log(2H)) on every partial tent.

Here are uniform checks. Write τ(t)=exp(−t/M)(1−|t−M|/H)_+. One has
  R̃−(2Ψ(k)−k)=(S−1)k+(-1)^k(L−k)+q−(2Λ(k)−1).
The alternating term costs O(M) by bounded variation and Chebyshev, as does the last term in absolute value. On partial tents (S−1)k costs O(M log(2M)) by SeriesResidual §2. For the full tent use f(t)=t τ(t), extended by zero. In S(k)=2C₂∑_{2d|k} w(d), one has ∑_{D<d≤2D}w(d)≪1: expand the nonnegative divisor majorant of d w(d) from SeriesResidual and count multiples. For d≤H the difference between ∑_n f(2dn) and (2d)⁻¹∫f is O(d M/H), by the trapezoid rule and Var(f′)≪M/H (including corners). The same unit-grid comparison gives ∑ f(k)=∫f+O(M/H). For H<d≤M the difference is O(M) by support; above M only the integral O(MH/d) remains. Since C₂∑ w(d)/d=1, the full error is O(M log(2M/H)).

For q let X=N_j. Any intersecting support has X≤3M, and ∑_{X≤3M} X≪M. A partial window gives O(X log² X log(2H)) by the harmonic sum on either side. For a full window use the same sign pairing throughout: |τ(X+d)−τ(X−d)|≪min(1,d/H). The sum of this bound divided by d over d≤H is O(1); for d>H at most O(H) values can meet the support, also costing O(1). If H≤X^(3/4), log X≪log(2M/H), sufficient. If H>X^(3/4), use the stronger O(√X/H) instead of O(1), absorbing log² X. This proves both simultaneous window bounds.

Nevertheless on N=N_j the even W pairing against R̃−S L is ≫ N log³ N. The q contribution has that size by the plateau above and a harmonic sum; earlier supports are negligible by the Gevrey tail, later ones absent. The other contribution (2·1_even−S)(L−k) costs O(N log N) by the bounded discrepancy and variation argument of SeriesResidual. Thus even having all translated full and partial tent estimates together, the singular-series correction, and cumulative monotonicity does not force the required bound by itself. No claim is made that R̃ is an additive convolution of the primes.
