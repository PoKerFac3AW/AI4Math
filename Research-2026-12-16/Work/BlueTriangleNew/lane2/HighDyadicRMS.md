# Unconditional minor-arc input; actual high additive shells meet ordinary RMS under RH
Paper proof. This is an integer dyadic-window estimate, not the longer
logarithmic RMS of OddLogRMS, nor an individual-N result. Its route is on
the original additive side. It does NOT identify an isolated hard-truncated
zero polynomial with a smoothed prime sum.

Take X large, L=log X, n∈[X/2,3X] integral, and one smooth real η as in
SeriesResidual §1. Fix the same polynomial for this whole block:
  E_X(t)=∑_{m≥1} (Λ(m)−1) η(m/(3X)) e(mt).
Let b_X be any measurable multiplier of modulus ≤1 supported on
X^{−1/7}≤|t|≤1/2 (circle coordinates). Define
  H_X(n)=∫ b_X(t) e(−nt) E_X(t)²/(1−e(t)) dt.
Under ordinary RH,
  ∑_{X/2≤n≤3X}|H_X(n)|² ≪ X³ L³ (log L)².                              (1)
Thus the RMS is O(X L^{3/2} log L), smaller than X L². In particular
the whole indicated high-frequency contribution is negligible relative
to X L² outside O(X(log L)²/L) integer centers. The multiplier is fixed
across n. When b_X is the indicator of that band, this is the actual
high piece of the sharp triangle: the exact principal value identity
(1) of AdditiveSaddle with N=n holds with E_X instead of E, since every
index of a contributing pair is ≤3X. The remaining low piece includes
the zero-frequency correction E_X(0)²/2. All arbitrary n-dependent
artificial extension issues are thus avoided.

## 1. A uniform exponential-sum bound
Unconditionally, in this band, with Q=1/|t|∈[2,X^{1/7}],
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

Suppose now q<Q L^{24}. For all sufficiently large X we have q≤X^{0.145}.
Discard a smooth initial range m≪X^{0.915} at cost O(X^{0.915}) by
Chebyshev, acceptable since X/√Q≥X^{13/14}. Partition the rest smoothly
into dyadic m≈Y, Y≥c X^{0.915}, Y≤12X with bounded scaled derivatives
before the factor e(βm). The initial partition may use the usual fixed
smooth dyadic cutoffs, discarding whole lower blocks. We claim uniformly
  ∑_{χ mod q} |∑_{m≥1} Λ(m)χ*(m) g_Y(m/Y)e(βm)| ≪ Y,                      (3)
where χ* is the primitive inducer and g_Y the scaled smooth profile in
[1/2,2]. This is a sum over the φ(q) characters of a **single** modulus.

Here are details of the zero estimate. We use Jutila's proved log-free
density theorem in the form (1.1), (1.2), (1.4) of Thorner–Zaman,
https://arxiv.org/pdf/2208.11123 (including exceptional zeros). For
Z=X^{0.145} and σ≥4/5, the number with multiplicities of zeros ρ
with Re ρ>σ and |Im ρ|≤Z across all primitive conductors ≤Z is
  ≪ Z^{6.1(1−σ)}.
The map χ↦χ* for one fixed modulus is injective. Set B=L^{60}≤Z.
For the relevant ρ with |Im ρ|≤B, Re ρ>4/5, the sum of Y^{Re ρ−1}
over these characters is bounded absolutely. Indeed group by
j/L≤1−Re ρ<(j+1)/L. For strata meeting 4/5 use the clipped threshold
max(4/5,1−(j+1)/L). The j-th cost is
  ≪ exp(6.1·0.145 (j+1)−0.914 j),
a convergent geometric series. The zeros of real part ≤4/5 together
cost ≪ q(B+1) log(2qB) Y^{-1/5} ≪1 by ordinary character zero counts.
No hypothesis on zeros of Dirichlet L-functions is being made.

For completeness, H_Y(s)=∫₀^∞ g_Y(v)e(βYv)v^{s−1}dv is bounded by
a fixed constant on 0≤Re s≤1, even at height comparable to the additive
modulation. For −1/2≤Re s≤2, repeated integration by parts in log v gives
  |H_Y(s)|≪_j (1+L^{24})^j (1+|Im s|)^{-j}.
Shift the Mellin integral of −L'/L(s,χ*)Y^s H_Y(s) from 2 to −1/2.
This gives the principal pole once, the nontrivial zero contributions
−Y^ρ H_Y(ρ), and at most one trivial zero at 0 per character. These
are the standard smoothed explicit formula residues. Horizontal limits
can be taken on heights avoiding zeros; the new line has logarithmic
derivative O(log(2q(2+|Im s|))) by the primitive functional equation
and absolute convergence at 3/2. Its total over the characters is
O(qY^{-1/2} L^{O(1)}), and the trivial residues cost O(q). For zeros
above B, take j=6 and use O(log(2q(2+|k|))) zeros per unit interval per
character. Their cost divided by Y is ≪ q L^{144} B^{-5} log(2qB).
**This last bound alone is not sufficient for polynomial q.** Instead
use the following split, which is needed for (3):
* For B<|Im ρ|≤Z, Re ρ>4/5, the preceding log-free geometric estimate
  already treats all heights up to Z, even with just |H_Y|≪1.
* For Re ρ≤4/5 at every height, use Y^{-1/5} and the unit zero counts
  with the displayed decay above B. This costs ≪q L^{O(1)}Y^{-1/5}.
* For |Im ρ|>Z at any real part, the same j=6 computation costs
  ≪ q L^{144} Z^{-5} log(2qZ) ≪1.
This proves (3), with a fixed constant independent of the shell.

For (m,q)=1 expand e(am/q) in multiplicative characters. Every Fourier
coefficient has modulus at most √q/φ(q): if χ is induced by χ* of
conductor d|q, its Gauss sum is μ(q/d)χ*(q/d)τ(χ*) up to conjugation
and the unit factor from a. This follows by inclusion-exclusion on
(m,q)=1 and summing lifts modulo d. Its modulus is ≤√d including the
conductor-one case. Nonunits with Λ(m)≠0 are powers of primes dividing q,
whose total mass is O(L²). The same O(L²) bound per character permits
replacement by χ* in the weighted sum, since their values differ only
at those primes. Consequently a block costs
  O((√q/φ(q))Y + √q L² + L²).
The elementary q/φ(q)≪log log(3q) follows by splitting primes at log(3q)
and using Mertens' product bound below the split. Sum the geometric Y
terms, absorbing O(√q L³+L³); this proves (2).

## 2. Parseval and the genuine gain
By MicrolocalRH (3) at scale 3X,
  ∫_{|t|≤2V/X} |E_X(t)|²dt ≪ V log²(2V)
for V≤X/8. On V/X≤|t|≤2V/X with V≥X^{6/7}, (2) gives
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
and it does not remove the lower shells V<X^{6/7}. In particular the
result is not an assertion about isolating q>N/2 denominators or
restricting an arbitrary summand of a prior zero-pair decomposition.

