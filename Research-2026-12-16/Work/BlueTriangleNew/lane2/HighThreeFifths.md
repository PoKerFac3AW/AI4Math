# Actual high additive frequencies down to X^(3/5) log^8 X

Paper proof, replacing the zero-density argument of HighQuarterRMS and
HighBeyondQuarter. It needs neither Jutila interpolation nor a new detector.
It is an ordinary integer second moment, not a pointwise estimate.

Fix X large, L=log X, e(t)=exp(2πit), and a smooth real η supported on
[0,2] on the nonnegative half-line, equal to 1 on [0,1]. Put
  E_X(t)=∑_{m≥1} (Λ(m)−1)η(m/(3X)) e(mt).
Take any one measurable multiplier |b_X|≤1 supported on
  X^{−2/5} L^8 ≤ |t| ≤ 1/2
in circle coordinates, and define
  H_X(n)=∫ b_X(t)e(−nt)E_X(t)²/(1−e(t)) dt.
Under ordinary RH,
  ∑_{X/2≤n≤3X} |H_X(n)|² ≪ X³ L³(log L)².                            (1)
Thus the RMS is O(X L^{3/2} log L), and each fixed a>0 has at most
O_a(X (log L)²/L) exceptions to |H_X(n)|≤a X L². At threshold X L^{7/4}
the count is O(X(log L)²/√L). When b_X is the band indicator this is
the actual high part of the centered triangle for all these integers:
the principal-value identity in AdditiveSaddle (1) holds with E_X because
every contributing pair has indices ≤3X. The atom E_X(0)²/2 is assigned
to the remaining low part.

## 1. Uniform prime-sum bound, without RH

For Q=1/|t| in [2,X^{2/5}/L^8] we have
  |E_X(t)| ≪ X Q^{-1/2} log L.                                        (2)
Take t>0 by conjugation. Approximate t=a/q+ξ with (a,q)=1, 1≤q≤M,
|ξ|≤1/(qM), M=⌊X/(Q L^{24})⌋. Necessarily a≥1 as M>Q. Thus q≥Q/2
and |ξ|X≤4L^{24}. Geometric summation and partial summation handle
the unweighted term at cost O(Q).

For q≥Q L^{24}, use Vaughan's classical estimate as quoted in Tao,
https://arxiv.org/pdf/1201.6656 (1.3), allowing log⁴. For q≤y≤6X,
  |∑_{m≤y} Λ(m)e(mt)| ≪ (X/√q+√(Xq)+X^{4/5}) L⁴ ≪ X/√Q,
since |ξ|≤q^{-2}. For y<q Chebyshev gives O(q)=O(X/√Q).
Partial summation then covers η.

Now suppose q<Q L^{24}, so q≤X^.404 for large X. Also q≥2, since
t≤1/2 and 1/M<1/2. Set T=X^.004. Use Thorner–Zaman,
https://arxiv.org/pdf/2108.10878, p.4 Theorem 2.1 (2.1):
the unconditional, fixed-modulus estimate, including any exceptional
real zero, is
  ∑_{χ mod q} Nχ(σ,T) ≪_δ (qT)^{(12/5+δ)(1−σ)}.
Here Nχ counts zeros of real part ≥σ and height ≤T. No use is made
of (2.2), which would distinguish an exceptional character. With δ=.01
we have (qT)^{2.41}≤X^.984. Nontrivial zeros of each primitive inducer
χ* are also zeros of χ. Consequently
  ∑_{χ mod q} ∑_{ρ of χ*, Re ρ≥1/2, |Im ρ|≤T} X^{Re ρ−1} ≪ 1,             (3)
by binning j=⌊(1−Re ρ)L⌋ and summing exp(.984(j+1)−j).
The lower half may be discarded by trivial counts, without symmetry.

For completeness discard m≪X^.79 by a smooth cutoff and Chebyshev,
then partition the rest smoothly into dyadic blocks cX^.79≤Y≤12X,
with scaled profiles g_Y on [1/2,2] having uniformly bounded derivatives.
For the primitive sum with weight g_Y(m/Y)e(ξm) put
  G_Y(s)=∫₀^∞ g_Y(v)e(ξYv)v^{s−1}dv.
On −1/2≤Re s≤2 we have G_Y=O(1), and also
  |G_Y(s)|≪_k (1+L^{24})^k(1+|Im s|)^{-k}
by integration by parts in log v. Mellin inversion with −L'/L(s,χ*)
and a shift to −1/2 now yield
  ∑_Y ∑_{χ mod q} |∑_{m≥1} Λ(m)χ*(m)g_Y(m/Y)e(ξm)| ≪ X.                 (4)
Indeed the principal pole contributes O(∑Y)=O(X); (3) bounds the
upper-half real-part zeros up to T using ∑_Y Y^{Re ρ}≪X^{Re ρ}.
Those below 1/2 up to T cost O(q T X^{1/2} L²)=o(X) by the usual unit
zero count. All higher ordinates contribute
O_k(X q L^{24k+2} T^{1−k})=o(X) for k=200. Trivial zeros at zero
cost O(q L); the new vertical integral costs O(q X^{−.395} L^{O(1)})
by the functional equation and absolute convergence on Re s=3/2.
As usual take horizontal limits avoiding zero ordinates; polynomial
bounds along such lines suffice by rapid Mellin decay.

Expand e(am/q) on units in characters mod q. All coefficients have
modulus ≤√q/φ(q): for a primitive inducer of conductor f|q the Gauss
sum has modulus |μ(q/f)χ*(q/f)|√f by inclusion-exclusion, also for
f=1. Nonunit prime powers have total Λ mass O(L²) and the same
bound per character covers replacing χ by χ*. Hence these blocks
cost O((√q/φ(q))X + √q L³ + L³), using (4). Mertens' product bound
gives q/φ(q)≪log log(3q). Since q≥Q/2 this proves (2).

## 2. The ordinary second moment

By MicrolocalRH (3) at scale 3X, under ordinary RH,
  ∫_{|t|≤2V/X} |E_X(t)|²dt ≪ V log²(2V)
for V≤X/8. On V/X≤|t|≤2V/X, V≥X^{3/5}L^8, (2) gives
sup |E_X|²≪ X V (log L)². Thus the integral of |b_X E_X²/(1−e(t))|²
on this shell costs at most
  C (X/V)² · X V (log L)² · V log²(2V) ≪ X³ L² (log L)².
Sum over O(L) disjoint shells. For |t|≥1/8 use Chebyshev and Parseval,
∑_{m≤6X} Λ(m)²≪ X L, giving O(X³ L). Parseval in n proves (1).
No independent errors across moving n-dependent multipliers are summed.

The limit here comes from Vaughan's X^{4/5} term, not from the
fixed-modulus zero density. Neither the remaining |t|<X^{−2/5}L^8
nor exceptional individual centers are estimated by (1).
