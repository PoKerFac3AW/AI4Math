# A full-square spectral estimate and the exact missing logarithms (paper, not Lean)

Notation matches lane1/DeltaFirstMixed.md and BlueSmoothTarget. Throughout assume RH
for analytic estimates, not for finite mask or Euler identities. Write e(x)=exp(2πix),
H_h f(i)=∑_{0≤d<2h} ε_d f(i−d), ε=+1 then −1 on the two halves.
Take N≥4, 1≤h≤N, M≤N, X≥2h, 2(X+lJ)+1≤M, 1≤J≤N, 2^l≥N².
The common clip Y=X+j₁+…+j_l, 0≤j_i<J, is averaged uniformly, and is the same
on both reflected factors. Let I=(N/2,U] with integer U≤N. Assume P,Q≤N/2 and
T<N²/4. Only the specified square is under discussion; a result for a square does
not by itself pay its cross terms with the remaining denominators.

## A. Use the original Farey indices before any determinant substitution

In BlueNearNarrow.guardDen the only tests on this square that remain are q≠r.
There is NO coprimality condition in that guard. For the piece of remFreq on I²,
first use BlueSmoothSum.distant_sum with the predicate q,r∈I, q≠r, ¬localEdge.
It restores the averaged distant terms at cost ≤3430 exp(6) Nh log N.
Next apply remove_local at each Y with predicate q,r∈I, q≠r and average its
bound ≤6860 exp(6) Nh log N. Finally restore the complete q=r rows (all reduced
numerators on both sides), not a selection of within-row cells. Their cost per Y
is at most 4Nh∑_{q∈I} q |b_q|² by packet_energy, power_mono and Young; here
b_q=μ(q) log(N/q)/q, so this is O(Nh). This order matters: we do not bound an
arbitrary signed submask of an already grouped row. The same restoration works
if one keeps any additional denominator-only restriction, and restores exactly
the diagonal denominators compatible with it. In particular the coprime-only
square needs no restoration of such rows. Do not mix these estimates with a
separate common-prime pruning without checking its extra predicate.

Write c_q(n)=∑_{a mod q,(a,q)=1} e(an/q). After these steps the full square is
exactly the Y-average of
  ∑_{Y<i<M−Y} H_h P_I(i) H_h P_I(M−i),      P_I(n)=∑_{q∈I} b_q c_q(n).
Indeed c_q is real by reflection, and the full reduced numerator sum gives the
two Haar translates directly. This does not pass through a non-unit Δ or rely
on any inverse between noncoprime denominators.

**Claim.** For each fixed ε>0, under RH,
  ∑_{2h<i≤N} |H_h P_I(i)|² ≪ε N^{1+ε}h.                      (A)
Consequently this entire original Fourier square including the cuts costs
Oε(N^{1+ε}h) for each M. The result below also proves that order for the
coprime-only square, hence for the full double discrepancy EE in
DeltaFirstMixed §4 after subtracting DL, LD and DD there. This is not the
required O(Nh log N). All comparisons restoring cuts remain at the original
logarithmic budget, not just the ε budget.

## B. Exact univariate transform and dilation estimate

For Re z>1, c_q(n)=∏_{p|q}(p·1_{p|n}−1) for squarefree q yields
  F_I(z)=∑_{n≥1}P_I(n)n^{-z}
        =ζ(z)∑_{q∈I} μ(q)log(N/q)∏_{p|q}(p^{-z}−p^{-1}).   (B)
The pole at z=1 is removable since 1∉I. This formula involves no auxiliary
cofactor sum. Use a smooth interpolation f_N(x) equal to log(1/x) on the
selected lattice x=q/N and zero elsewhere on that lattice. Concretely take
log(1/x) times two C∞ cutoffs with transitions strictly inside the two adjacent
open mesh intervals at the endpoints. For empty I take zero. Its Mellin transform
W(s)=∫ f_N(x)x^{s−1}dx satisfies for 0≤Re s≤1 and every j≥1
  |W(s)| ≪_j min(1,(1+|s|)^{-1}, N^{j−1}(1+|s|)^{-j}).
This follows by j integrations by parts in log x; the transition widths are
comparable to 1/N. For c=1/log N, Mellin inversion at n and multiplication of
the Euler factors give the absolutely convergent integral
  P_I(n) = (2πi)^{-1}∫_{(c)} W(s)N^s [n]D_s ds,
  D_s(z)=ζ(z)∏_p (1+p^{-1−s}−p^{-z−s})
        =ζ(1+s) ζ(z)/ζ(z+s) R_s(z),                       (C)
where [n] denotes the ordinary Dirichlet coefficient in z. Indeed for fixed n
the absolute Euler product is bounded by ζ(1+c)2^{ω(n)}. For x=p^{-1−s},
y=p^{-z−s}, R has local factor (1+x−y)(1−x)/(1−y)=1+(xy−x²)/(1−y).
It is absolutely summable as a Dirichlet series in z, uniformly on Re z≥1/2;
i.e. ∑ |R_s[d]|/√d ≪1. In particular R_s(1) need not be one; use (B) to
see full-sum cancellation at 1. At s=0, however, R_0(z) is not identically
one: the exact s-residue is R_0(z), NOT a point mass. The ratio ζ(z)/ζ(z+s)
itself equals one at zero. The residual coefficients have absolutely summable
d^{-1/2} norm and are harmless by the sparse estimate below. Equivalently for
fixed n the s-residue is ζ(2)^{-1}∏_{p|n}1/(p+1), as follows by taking the
residue of the fixed-n Euler product. This is the density, not its discrepancy.

Define a_s(n)=∑_{d|n} μ(d)d^{−s}; its series is ζ(z)/ζ(z+s).
For any σ=1/2+δ with 0<δ<1/4, 0<η<1/4, RH implies
  |ζ(σ+it)/ζ(σ+s+it)| ≪_{δ,η} (2+|t|)^{2η}(2+|s|)^η.     (D)
For completeness, both ζ and 1/ζ are ≪_{δ,η}(2+|t|)^η uniformly on the
fixed strip Re z≥σ outside a fixed neighborhood of 1. For |t|≥4 take log ζ
on a disk centered at 2+it of radius 3/2−δ/4, choosing the Euler series at
the center. RH ensures no zeros or poles there. Polynomial growth gives
Re log ζ ≪ log(2+|t|); Borel–Carathéodory bounds |log ζ| on the disk of
radius 3/2−δ/2 by the same order. On radius 1/2 it is bounded absolutely.
Hadamard three circles on radius 3/2−δ gives o(log(2+|t|)), uniformly.
The low-t inverse is bounded including its zero at 1. This proves (D).

Let A_s(x)=∑_{n≤x}a_s(n), E_s(x)=A_s(x)−x/ζ(1+s), x>0. For x≥2H, H>0,
write Δ²_H E(x)=E(x)−2E(x−H)+E(x−2H), taking E(0)=0.
Mellin inversion in L²_loc gives
  E_s(x) = (2π)^{-1}∫_{ℝ} ζ(z)/ζ(z+s) x^z/z dt, z=σ+it.
To justify this, apply Perron in distributions against a smooth, compactly
supported test function in x>0, initially Re z>1; rapid decay permits
shifting to σ, crossing just the linear residue. By (D) with η<1/4 the
right side divided by x^σ is L²(dx/x) by Plancherel, giving equality a.e.

For 1≤H≤Z/2 consider ∫_{2H}^Z |Δ²_H E_s(x)|² dx. Let L=Z/H.
For |t|>L, Plancherel and translation bound the integral by
  O_{δ,η}(Z^{2σ+1}(2+|s|)^{2η} L^{−1+4η}).
For |t|≤L differentiate the truncated inverse once; its derivative has
squared integral on (0,Z] bounded by
  O_{δ,η}(Z^{2σ−1}(2+|s|)^{2η} L^{1+4η})
by Plancherel with weight x^{−2(σ−1)}dx/x. Translation and Cauchy cost
at most 4H² times this. Thus the total is
  ≪_{δ,η} Z^{1+2δ+4η} H (2+|s|)^{2η}.                    (E)
For the dilate a_{s,d}(n)=1_{d|n}a_s(n/d), discrete Haar sums are constant
on the translated strips i≤x<i+1 after replacing i by x in the summatory
difference. Change variables x→x/d, taking Z=(N+1)/d and H=h/d. When d≤h
the linear residue cancels and (E) proves
  ∑_{2h<i≤N}|H_h a_{s,d}(i)|²
      ≪_{δ,η} (Nh/d) N^{2δ+4η}(2+|s|)^{2η}.              (F)
When h<d≤N each window contains at most two multiples of d, each multiple
appears in at most 2h windows, and |a_s(n)|≤τ(n)≪δ N^δ proves the same
bound. For d>N the left side is zero.
Minkowski in (C), ∑|R_s[d]|/√d≪1, |ζ(1+s)|≤ζ(1+c)≪log N, and
∫ |W(c+it)|(2+|t|)^η dt ≪η N^η prove (A) by taking δ,η sufficiently small.

## C. The coprime EE and arbitrary common-prime restrictions

Let x=p^{-1−s}, y=p^{-z−s}, x'=p^{-1−t}, y'=p^{-w−t}.
For the coprime square use two copies of the interpolation and two coefficient
variables z,w. The local factor after extracting ζ(z)ζ(w) is
  1+x−y+x'−y'.
It is not the unrestricted product; allowing a shared p adds (x−y)(x'−y').
One can choose independently at each p whether to forbid it. After extracting
ζ(1+s)ζ(1+t)ζ(z)ζ(w)/(ζ(z+s)ζ(w+t)), the remainder has coefficients R[d,e]
with
  ∑_{d,e≥1} |R[d,e]|/(de)^{1/2+δ} ≪δ 1.                  (G)
Indeed multiply by (1−x)(1−x')/((1−y)(1−y')); all first-order terms cancel,
and the coefficient absolute sum of the higher terms at the indicated weights
is Oδ(p^{-1−2δ}), including the geometric tails. For each d,e the two
translated Haar factors separate exactly. Bound their reflected sum by
Cauchy and (F), then use (de)^δ≤N^{2δ} for d,e≤N and (G). The two Mellin
integrations cost at most Oη(N^{2η} log²N) after including the two ζ(1+s)
factors. This proves the same Oε(N^{1+ε}h) for all these masks, uniformly
in which primes were forbidden. Apply §A and the DL, LD, DD estimates of
DeltaFirstMixed to obtain the asserted EE estimate. This is for the whole EE
sum with both Haar signs, not separate absolute values of individual shifts.

## D. An exact ratio test for the missing logarithm, and its limitation

For the unrestricted square (B), σ=1/2+1/log N (N≥e^4), L=(N+1)/h,
the single estimate
  ∫_{ℝ} |F_I(σ+it)|² min(1,L²/(1+t²)) dt ≪ L log N       (H)
suffices to replace (A) by O(Nh log N). In fact repeat the low/high proof
with F_I instead of the ratio and d=1: both parts are bounded by a constant
times h² times the left side of (H), since (N+1)^{2σ−1}=O(1).
This is sufficient, not necessary. Formula (B) is a finite exact polynomial
times ζ and preserves *all* cancellation in the Mellin average. In (C) the
ratio must stay inside that average to avoid wasting logarithms. At s=0 the
ratio cancels and the pole has precisely the density residue described above;
EE centering removes the analogous s=0 and t=0 terms in the coprime model.
But on the line s=c+iu the fixed-width shell transform converges for fixed u
to ∫_{1/2}^{U/N} log(1/x)x^{iu−1} dx when U/N has a limit (with that limiting
endpoint). For any fixed nondegenerate limiting interval this transform is
nonzero throughout a neighborhood of zero, including some fixed u≠0.
Thus removal of the pole does NOT force |u|≪1/log N. The sharp edge also
gives a long transform tail. Replacing ζ(z)/ζ(z+s) by 1 on the remaining
integral is unwarranted. A pole at a zero of ζ(z+s) need not be compensated by
the numerator when Im s is bounded away from zero. Nor does a bound on the
ratio for each s with constants depending arbitrarily on Re z−1/2 suffice.

Bui–Florea–Heycock, “Small values of the Riemann zeta-function near the
critical line”, https://arxiv.org/pdf/2610.27591, Theorems 1.1 and 1.3:
the critical-scale upper bound in Theorem 1.1 concerns k<1/2 for moments
|ζ|^{-2k}. Theorem 1.3 with k=1 assumes a shift at least of order
1/(√log T log log T). At T=N^β (0<β<1 fixed) this is much larger than
our shift 2/log N. Enlarging Re z by this amount would introduce a
super-logarithmic N^{2(Re z−1/2)} in the argument. Also a marginal negative
moment alone is not a mixed ratio bound. No such unproved moment is invoked
in (A)–(G). In particular the epsilon bound is not a proof of (H), the
frozen estimate, or any official submission.

