# Unconditional minor-arc input; actual high additive shells meet ordinary RMS under RH
Paper proof. This is an integer dyadic-window estimate, not the longer
logarithmic RMS of OddLogRMS, nor an individual-N result. Its route is on
the original additive side. It does NOT identify an isolated hard-truncated
zero polynomial with a smoothed prime sum.

Fix 0<ε<1/20 and take X large, L=log X, n∈[X/2,3X] integral, and one smooth real η as in
SeriesResidual §1. Fix the same polynomial for this whole block:
  E_X(t)=∑_{m≥1} (Λ(m)−1) η(m/(3X)) e(mt).
Let b_X be any measurable multiplier of modulus ≤1 supported on
X^{−1/4+ε}≤|t|≤1/2 (circle coordinates). Define
  H_X(n)=∫ b_X(t) e(−nt) E_X(t)²/(1−e(t)) dt.
Under ordinary RH,
  ∑_{X/2≤n≤3X}|H_X(n)|² ≪ X³ L³ (log L)².                              (1)
Thus the RMS is O(X L^{3/2} log L), smaller than X L². In particular
for each fixed a>0 the number of integer centers with |H_X(n)|>a X L²
is O_{a,ε}(X(log L)²/L). At threshold X L^{7/4} the exception count
is O_ε(X(log L)²/√L). Constants may depend on ε throughout. The multiplier is fixed
across n. When b_X is the indicator of that band, this is the actual
high piece of the sharp triangle: the exact principal value identity
(1) of AdditiveSaddle with N=n holds with E_X instead of E, since every
index of a contributing pair is ≤3X. The remaining low piece includes
the zero-frequency correction E_X(0)²/2. All arbitrary n-dependent
artificial extension issues are thus avoided.

## 1. A uniform exponential-sum bound
Unconditionally, in this band, with Q=1/|t|∈[2,X^{1/4−ε}],
  |E_X(t)| ≪ X Q^{-1/2} log L.                                               (2)
By conjugation take t>0. Dirichlet approximation with M=⌊X/(Q L^{24})⌋
gives t=a/q+β, (a,q)=1, 1≤q≤M, |β|≤1/(qM). Since q/Q differs from a
by ≤1/M and q≥1, a≠0 and q≥Q/2. In particular |β|X≤4L^{24}.

For q≥Q L^{24} the classical Vaughan minor-arc estimate, in its weaker
log⁴ version, gives on partial sums to y≤6X with y≥q
  |∑_{m≤y} Λ(m)e(mt)| ≪ (X/√q+√(Xq)+X^{4/5}) L⁴.
See e.g. Tao, https://arxiv.org/pdf/1201.6656, (1.3), with the reference
there to the classical theorem; |β|≤q^{-2}. For y<q use Chebyshev and
q≤M. Partial summation against the fixed scaled weight suffices: each
bound is O(X/√Q). The unweighted term throughout costs O(Q) by geometric
summation and partial summation.

Suppose now q<Q L^{24}. For all sufficiently large X we have q≤X^d,
d=1/4−ε/2. Discard a smooth initial range m≪X^{0.87} by Chebyshev,
acceptable since X/√Q≥X^{7/8}. Partition the rest smoothly into dyadic
m≈Y, c X^{0.87}≤Y≤12X with bounded scaled derivatives before modulation.
We prove the summed version
  ∑_Y ∑_{χ mod q} |∑_{m≥1} Λ(m)χ*(m) g_Y(m/Y)e(βm)| ≪ X,                  (3)
where χ* is the primitive inducer and g_Y the scaled profile in [1/2,2].
This inner sum is over φ(q) characters of one fixed modulus.

### 1a. Near-one zeros
Use Jutila's log-free density theorem as stated by Thorner–Zaman,
https://arxiv.org/pdf/1906.07717, (1.6) and the description of F₁ on
page 1. For σ≥4/5 the total count of zeros of real part ≥σ (or >σ)
and height up to B across primitive conductors ≤Z is
  ≪_δ (Z² B)^{(2+δ)(1−σ)}.
A fixed absolute inflation of Z absorbs archimedean conductor conventions.
This is the hybrid version; the equal-parameter statement in
https://arxiv.org/pdf/2208.11123 (1.4) is not enough for this extension.
Let Z=X^d, B=X^{ε/100}, and choose δ=ε. Since (2d+ε/100)(2+δ)<1 there is c_ε>0
with (Z² B)^{2+δ}≤X^{1−c_ε} for large X. The map χ↦χ* at fixed q
is injective. Thus across χ mod q the zeros ρ of χ* with Re ρ>4/5
and |Im ρ|≤B satisfy
  ∑ X^{Re ρ−1} ≪_ε 1.
Indeed group by j/L≤1−Re ρ<(j+1)/L, bounding the contribution by
exp((1−c_ε)(j+1)−j) up to constants, using the threshold clipped at 4/5.
This includes any exceptional real zero.

### 1b. Intermediate zeros: a fixed-modulus argument
For q<X^{1/10} the zeros of real part ≤4/5 and height ≤B already
cost O(q(B+1)log(2qB) X^{-1/5}) in this normalized sum. Suppose
q≥X^{1/10}. For 3/4≤σ≤4/5 we claim that the number of nontrivial
zeros of χ*, over χ mod q, with σ≤Re ρ≤4/5 and |Im ρ|≤B, is
  ≪_ε L^{C} (B+1)² q^{(4+2δ)(1−σ)}.                                           (4)
The unique principal character can be included by the ordinary O(B log(2B))
zero count. For any other χ a zero of L(s,χ*) is also a zero of L(s,χ).
Use Pólya–Vinogradov for the primitive character, and inclusion-exclusion
at primes dividing q but not its conductor. This gives
  |∑_{m≤y} χ(m)| ≪ τ(q)√q log(2q)
uniformly. With Z₀=⌊q^{1+δ}⌋, partial summation at ρ=σ'+it gives
  |∑_{m≤Z₀} χ(m)m^{-ρ}| ≪ (B+1) τ(q)√q log(2q) Z₀^{-σ'}.
Here the full Dirichlet series converges for Re ρ>0 and vanishes.
Multiply by ∑_{l≤q} μ(l)χ(l)l^{-ρ}, of modulus O(q^{1−σ'}) since
σ'≤4/5. The product is o(1) uniformly: the exponent is
3/2−2σ'−δσ'+ε/10+o(1) ≤−3δ/4+ε/10+o(1), using q≥X^{1/10}.
In the product the coefficient of 1 is 1, and the coefficients for
2≤n≤q vanish by Möbius inversion. Consequently every counted nonprincipal
character has at some point in the rectangle a polynomial
  G_χ(s)=∑_{q<n≤q Z₀} a_n χ(n)n^{-s}
of modulus at least 1/2, with coefficients independent of χ and
|a_n|≤τ(n).

For each dyadic block D<n≤2D with D≥q (truncate at q Z₀), orthogonality
of all characters mod q and Cauchy in residue classes bound the squared
norm summed over χ at σ''+it by
  ≪ (q+D) ∑_{D<n≤2D} τ(n)² n^{-2σ''}
  ≪ D^{2−2σ} L³
for σ''≥σ, using τ(n)²≤τ₄(n) and elementary harmonic summation.
One derivative in either real variable, or both, costs at most L⁴
in this square bound. Summing the O(L) blocks by Cauchy and integrating
over [σ,σ+1]×[−B−1,B+1], the elementary two-variable Sobolev inequality
(first apply the one-dimensional unit-interval inequality in each
coordinate) bounds ∑_χ sup |G_χ|² on the required rectangle by
  ≪ L^{C} (B+1) (q Z₀)^{2−2σ}.
This counts characters, and multiplying by the per-character zero count
O((B+1) log(2qB)) proves (4), including multiplicities.
Since d(4+2δ)≤1−1.5ε, (B+1)²≪X^{0.02ε}, and 1−σ≥1/5, (4) in bins of length 1/L now gives a
power saving in ∑ X^{Re ρ−1} for these zeros. Lower zeros with real part
<3/4 cost ≪ q(B+1) log(2qB) X^{-1/4}=o(1).

### 1c. Smooth Mellin tails and the sum over Y
Let H_Y(s)=∫₀^∞ g_Y(v)e(βYv)v^{s−1}dv. It is bounded by a fixed constant
on 0≤Re s≤1, including at heights comparable to the modulation.
On −1/2≤Re s≤2, repeated integration by parts in log v gives
  |H_Y(s)|≪_j (1+L^{24})^j (1+|Im s|)^{-j}.
Shift the Mellin integral of −L'/L(s,χ*)Y^s H_Y(s) from 2 to −1/2.
The residues are the principal pole once, nontrivial zeros with values
−Y^ρ H_Y(ρ), and at most one trivial zero at zero per character.
Horizontal limits can be taken on heights avoiding zeros; on the new
line the log derivative is O(log(2q(2+|Im s|))) by the primitive
functional equation and absolute convergence at 3/2. Its total over
the characters is O(qY^{-1/2} L^{O(1)}), harmless even after summing Y.
All nontrivial zeros with Re ρ<3/4 over **all heights** cost in total
  ≪ q L^{O(1)} X^{3/4}=o(X)
by ordinary unit zero counts and the preceding Mellin decay.
For Re ρ≥3/4 use ∑_Y Y^{Re ρ}≪X^{Re ρ}. The preceding density estimates
control |Im ρ|≤B. Beyond B, with j>400/ε+10, trivial unit zero counts
and the Mellin decay bound the total normalized mass, including the
Mellin factor, by
  ≪ q L^{24j} B^{1−j} log(2qB)=o(1).
The pole contributes O(∑Y)=O(X), proving (3).

For (m,q)=1 expand e(am/q) in multiplicative characters. Every Fourier
coefficient has modulus at most √q/φ(q): if χ is induced by χ* of
conductor d|q, its Gauss sum is μ(q/d)χ*(q/d)τ(χ*) up to conjugation
and the unit factor from a. This follows by inclusion-exclusion on
(m,q)=1 and summing lifts modulo d. Its modulus is ≤√d including the
conductor-one case. Nonunits with Λ(m)≠0 are powers of primes dividing q,
whose total mass is O(L²). The same O(L²) bound per character permits
replacement by χ* in the weighted sum, since their values differ only
at those primes. Consequently all blocks cost together
  O((√q/φ(q))X + √q L³ + L³).
The elementary q/φ(q)≪log log(3q) follows by splitting primes at log(3q)
and using Mertens' product bound below the split. Absorb O(√q L³+L³); this proves (2).

## 2. Parseval and the genuine gain
By MicrolocalRH (3) at scale 3X,
  ∫_{|t|≤2V/X} |E_X(t)|²dt ≪ V log²(2V)
for V≤X/8. On V/X≤|t|≤2V/X with V≥X^{3/4+ε}, (2) gives
  sup |E_X(t)|² ≪ X V (log L)².
Parseval in n for the fixed multiplier thus pays on one such shell
  ∫ |b_X(t) E_X(t)²/(1−e(t))|²dt
       ≪ (X/V)² · X V (log L)² · V log²(2V)
       ≪ X³ L² (log L)².
There are O(L) shells. For |t|≥1/8 use Chebyshev, Parseval and
∑_{m≤6X} Λ(m)²≪ X L for a cost O(X³ L). This proves (1) by disjoint
frequency integration; no triangle inequality over O(L) independent
errors has been used. The boundary shell can be truncated arbitrarily.

The theorem pays a positive proportion of the logarithmic frequency
range in an ordinary integer mean. It does not prove a pointwise saving,
and it does not remove the lower shells V<X^{3/4+ε}. In particular the
result is not an assertion about isolating q>N/2 denominators or
restricting an arbitrary summand of a prior zero-pair decomposition.

