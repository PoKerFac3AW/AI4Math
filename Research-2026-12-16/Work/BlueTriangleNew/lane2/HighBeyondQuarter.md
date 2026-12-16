# Crossing the quarter threshold by a hyperbolic zero detector

Paper supplement to HighQuarterRMS (same notation, principal-value convention,
smoothed E_X, and references). This remains an ordinary integer second moment,
not pointwise, and is not a Lean claim. For a single fixed multiplier |b_X|≤1
supported on X^{−.2529}≤|t|≤1/2, write
  H_X(n)=∫ b_X(t)e(−nt)E_X(t)²/(1−e(t)) dt.
Then, under ordinary RH,
  ∑_{X/2≤n≤3X} |H_X(n)|² ≪ X³ L^{3.82}(log L)²,  L=log X.               (1)
The RMS is O(X L^{1.91} log L), and each fixed a>0 has at most
O_a(X (log L)²/L^{.18}) exceptions to |H_X(n)|≤a X L².
The previous stronger L³ estimate still applies to the shorter high band
in HighQuarterRMS. Here the lower endpoint is V=X|t|=X^.7471.

## Uniform estimate

Unconditionally, for Q=1/|t|≤X^.2529,
  |E_X(t)| ≪ X Q^{-1/2} L^.41 log L.                                     (2)
Apply the Dirichlet approximation in HighQuarterRMS §1. The Vaughan case
q≥Q L^{24} still works (4/5<1−.2529/2). In the other case q≤X^d with
d=.253 for sufficiently large X. The initial range O(X^.87) remains
acceptable. The principal character in the additive Gauss expansion
can be handled separately by Chebyshev: before the Gauss coefficient
it costs O(X). The same smooth explicit formula as §1c is used for
the nonprincipal characters. For R=X^.0001 we will prove
  ∑_{χ mod q, χ≠χ₀} ∑_{ρ of χ*, Re ρ≥.74, |Im ρ|≤R} X^{Re ρ−1}
       ≪ L^.41.                                                           (3)
All counts include multiplicities. This suffices because lower zeros
at all heights cost ≪ q L^{O(1)} X^.74=o(X) in the unnormalized dyadic
Mellin sum, and the higher zeros outside R cost ≪ X q L^{24k+1}R^{1−k}
for fixed k=10000. The other contour, nonunit and imprimitive errors
of HighQuarterRMS §1c remain harmless, and the same Gauss coefficients
give (2). As there, (2) plus MicrolocalRH (3) and Parseval cost
O(X³ L^{2+.82}(log L)²) per shell, so (1) follows by frequency disjointness.

## Fixed-modulus detector

Assume X^.1≤q≤X^.253. For .74≤σ≤1 let D(σ) count the zeros in (3)
with real part ≥σ. We claim
  D(σ) ≪ L⁷ q^{a(1−σ)},   a=3.52 if σ<.98 and a=3.10 otherwise.            (4)
Take M=q^c, U=q^u, with
  (c,u)=(σ,2.5−σ)  for .74≤σ<.98,
  (c,u)=(1.001,1.55) for .98≤σ≤1.
At every zero ρ=β+iγ counted, L(ρ,χ)=0. Apply Pólya–Vinogradov and
partial summation to the sum over m for each individual ℓ:
  |∑_{ℓ≤M} μ(ℓ)χ(ℓ)ℓ^{-ρ} ∑_{m≤U/ℓ} χ(m)m^{-ρ}|
      ≪ τ(q)√q log(2q)(1+R) M U^{-β} = o(1).
Indeed .5+c−uσ=(1−σ)(.5−σ)≤−.0096 in the first case; it is ≤−.018
in the second, and R≤q^.001. The truncation U/ℓ is essential: two
independent cutoffs would not cancel all coefficients up to M. Group
by n=ℓm. As ∑_{ℓ|n, ℓ≤M} μ(ℓ)=1_{n=1} for n≤M, we obtain
  |G_χ(ρ)|≥1/2,   G_χ(s)=∑_{M<n≤U} a_n χ(n)n^{-s},
  a_n=∑_{ℓ|n, ℓ≤M} μ(ℓ),    |a_n|≤τ(n).

On a block D<n≤2D (trimmed at U, D≥M), for arbitrary coefficients v_n,
  ∑_{χ mod q} ∫_{−R−1}^{R+1} |∑ v_n χ(n)n^{-it}|²dt
      ≪ (qR+D)∑ |v_n|².                                                  (5)
Majorize the time interval by C exp(−t²/(4R²)); after orthogonality
the kernel in a row n is bounded by
  C qR ∑_{m≡n mod q, m≈D} exp(−c₀ R² (m−n)²/D²) ≪ qR+D,
giving (5) by 2|v_n v_m|≤|v_n|²+|v_m|².
With v_n=a_n n^{-x}, x≥σ−1/L, this costs
  ≪ L³(qR+D)D^{1−2σ} ≪ L³ q^{a(1−σ)}.
Here τ(n)²≤τ₄(n), U^{2/L}=O(1), and the D term uses 2u≤a. For the
qR term in the first case the exponent is at most
  1.001+σ(1−2σ)=(1−σ)(1+2σ)+.001≤3.52(1−σ);
in the second it is at most 2.002(1−σ). Summing O(L) dyadic blocks
by Cauchy makes this L⁵ q^{a(1−σ)} for G.

To count zeros, divide the real interval [σ,1] into bins of width ≤1/L.
For a bin starting at x₀ repeat the detector with threshold x₀ and its
corresponding c,u,a. By the submean inequality on disks of radius 1/L
around the zeros, sum |G_χ(ρ)|² over that bin. At any point the disks
for one character have multiplicity O(L) by the ordinary unit zero
count, and all lie in [x₀−1/L,x₀+2/L]×[−R−1,R+1]. Thus the count is
  ≪ L² · L · (3/L) · L⁵ q^{a(x₀)(1−x₀)}.
Bins have full length 1/L except possibly the last, and successive
bounds decrease geometrically since log q≥.1L and a(x₀) is nonincreasing.
This proves (4); for a singleton endpoint use a single bin.

## Interpolation with log-free density

For the near-one bins use Jutila as quoted in Thorner–Zaman
https://arxiv.org/pdf/1906.07717, (1.6), with strict real part >σ,
σ≥4/5. The characters at a fixed q inject into primitive conductors
up to Z=C X^.253. With δ=.0001, (Z²R)^{2+δ}≤X^{1.0124} for large X.
For j=floor((1−Re ρ)L)≤33 log L, use σ=1−(j+1)/L; the strict lower
inequality holds by the floor convention. The contribution to (3) is
  ≪ ∑_{j≤33 log L} exp(1.0124(j+1)−j) ≪ L^.4092.
For larger j with Re ρ≥.98 use (4) at max(.98,1−(j+1)/L). Their cost
is O(L^{7−33(1−3.10·.253)})=o(1). In [.74,.98) the bins have
j≥.02L−1 and (4) with the lower endpoint clipped at .74 gives a power
saving since 3.52·.253<1. Finally, if q<X^.1, use Jutila with Z=C X^.1
throughout Re ρ>.8 (threshold clipped at .8); now (Z²R)^{2+δ}≤X^.41
and the bin series converges uniformly. The rest costs O(q R L X^{−.2}).
This proves (3) including any exceptional real zero. No GRH was used.

In particular the stronger frequency coverage does not imply uniformity
in n. It does not control |t|<X^{−.2529} or the zero-frequency atom.
