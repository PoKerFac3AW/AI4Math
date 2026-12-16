# Coherent zero pairs and a finite real signature

Ordinary RH; analytic arguments on paper. Lean 4.36 checks exactly the
finite real algebra in §3 (SignedModes.lean). This is not a proof that
the coherent remainder is small, or a completed Lean proof of the triangle.

## 1. The actual coefficient and the cost of differences

Use lane2/MixedZeroTrim.md, equations (2),(6), or the untrimmed shell
before deleting rows. Let l=log(2V), lambda=1+log N,
exp((log N)^(2/3)) <= V <= N/lambda^2. Write J for the ordered multiset
of positive RH ordinates in [V/lambda^2,4 pi V], with separate indices
for multiplicities. Let psi be the fixed smooth real cutoff compactly
supported in (1/2,2), k(u)=kappa(lambda^2 u/V) the bounded real cutoff
of that note. Split off the entire fast *individual* phase:
  a(u)=k(u) exp(-i u log(uN/V)),
  H(s)=psi(s/(2 pi V)) s^(-3/2) exp(i s log(s/V))  for s>0, zero otherwise.
Then K(g,u)=a(g)a(u)H(g+u) exactly. Put
  B(x,y)=sum_{g,u in J} x_g y_u K(g,u),     B=B(1,1).
The shell in the triangle has multiplier 2N sqrt(2 pi) Re[e^(3 pi i/4) B].
This follows also from Z(u)=-sqrt(2 pi)e^(pi i/4) V sum_g K(g,u)
plus the error of MixedZeroTrim: -Im(e^(pi i/4) B)=Re(e^(3 pi i/4) B).
All the estimates here hold separately on each retained smooth shell,
in particular in the interior of a zero arc; there is no claim that a
hard edge cutting a shell has this same smooth transform.

For bounded x define the *dechirped* response on real v,
  F_x(v)=V sum_{g in J} x_g a(g) H(g+v).
Then
  ||F_x||_2 + ||F_x'||_2 << sqrt(l) ||x||_2,                              (1)
with continuous norms on the left and counting norm on the right.
In fact the angular Fourier transform of H obeys
  |Hhat(t)| <<_r V^(-1) (1+|t|)^(-r)
for any fixed r: scale s=Vz; z log z has positive second derivative
bounded below on [pi,4 pi], and outside a fixed frequency interval
use repeated integration by parts. On each unit t interval,
  integral |sum_g x_g a(g) exp(igt)|^2 dt << l ||x||_2^2
by majorizing with a translated Schwartz bump and applying the row-sum
bound on (1+|g-u|)^(-2) from the unit zero count. Plancherel with weights
1,t proves (1). In particular, uniformly for |x_g|<=C, both continuous
norms are O_C(sqrt(V) l). The function is supported in [-4 pi V,4 pi V].

Here is a directly checkable signed discrepancy test. For real or complex d on J
set D(v)=sum_{u<=v} d_u a(u), retaining repetitions. If
  integral_{-4 pi V}^{4 pi V} |D(v)|^2 dv << V,                            (2)
then for *any* bounded x,
  |B(x,d)|=|V^(-1) integral D(v) F_x'(v) dv| << l.                         (3)
Indeed the identity inside absolute values uses a minus sign by partial
summation, with both endpoints zero for F_x. There is no assumption on
spacing or independence. In particular a family of vectors with bounded
prefix sums after dechirping is removable at the target order, including
its mixing with the untouched actual vector. For bounded d, B(1,1) can
be replaced by B(1-d,1-d) at the same cost. For arbitrary d the right
side of (3) scales as l ||D||_2/sqrt(V); (2) denotes a norm ball, not a
literal linear subspace.

## 2. A simultaneous pairing rule for the full true input

Pair any disjoint consecutive entries (u,v), u<=v. In the sum
V^(-1) sum_u a(u) F_1(u) replace both contributions by
  V^(-1) [a(u)+a(v)] F_1(u).                                               (4)
**All** these replacements together cost O(l), since their intervals
have disjoint interiors and
  sum_pairs |F_1(v)-F_1(u)| <= integral |F_1'| << V l.
This holds for a pairing chosen after inspecting the exact ordinates,
not for pairing independently in every column. Where k=1, the modulus
of the new coefficient is exactly
  2 |cos((v log(vN/V)-u log(uN/V))/2)|.
Thus near odd multiples of pi, the actual fast phase cancels. Small
spacing by itself is not enough; a repeated zero gives *addition*.

One may perform (4) on both sides: after the first replacement the
new coefficients on the representatives are bounded by 2 in absolute
value, so the proof of (1) applies to them directly instead of x_g a(g)
(no division by k). More generally let P be any collection of those
pairs satisfying
  sum_{(u,v) in P} |a(u)+a(v)|^2 << V/l.                                   (5)
Then every index in P may be dropped on both sides for O(l) total error.
Indeed sum_{u in J} |F_x(u)|^2 << l (||F_x||_2^2+||F_x'||_2^2) << V l^3
by the unit count and one-dimensional Sobolev on each unit interval.
Cauchy in (4) proves the claim on the first side, then on the second
with the retained first input. This permits up to order V l pairs
when phase defects are O(1/l), compared with the O(V/l) arbitrary-row
allowance. No positive fraction of such pairs is presumed or proved.

A useful non-pair variant uses the same proof. In each unit interval
choose any disjoint consecutive groups with every internal partial sum
of a(u) bounded by C. Collapse each group to its final ordinate with
weight its total. The cumulative discrepancy between original and
collapsed measures is at most C everywhere, so (3) costs O_C(l)
simultaneously; the new weights are still bounded by C. Groups with
total squared mass O(V/l) may be discarded by the same sampling bound.
Large coherent blocks can remain. There is no claim of a bound on
their totals from ordinary RH alone.

## 3. A finite linear subspace and exact Lean signature

Periodize H on [0,32V]. This agrees with H on all sums g+u at issue.
For m integer put
  t_m=2 pi m/(32V),  c_m=Hhat(t_m)/(32V),  S={m : 1<=t_m<=5}.
Since 1+log z lies in (2,4) on [pi,4 pi], all other coefficients satisfy
  |c_m| <<_r V^(-3/2-r)(1+|t_m|)^(-r)
by nonstationary integration on the scaled support. Their absolute sum
is O_r(V^(-1/2-r)). The periodized function is smooth; its Fourier
series converges absolutely. Hence keeping only S costs O_A(V^(-A))
in B(x,y) for any A when ||x||_2,||y||_2<=C sqrt(#J), by Cauchy and
#J << V l. Within S we have |c_m| << V^(-2) by (1)'s transform bound.

Choose either square root p_m of exp(3 pi i/4)c_m, including 0 if needed,
and write
  A_m(g)+i B_m(g)=p_m a(g) exp(i t_m g).
For real x,y the retained rotated real form is exactly
  sum_{m in S} [(A_m dot x)(A_m dot y)-(B_m dot x)(B_m dot y)].              (6)
It is NOT the sum of the moduli squared. All directions d satisfying
  A_m dot d = B_m dot d = 0    for every m in S
are invisible even when mixed with arbitrary other real inputs. In
particular the common real kernel has codimension <=2 #S=O(V), whereas
#J is asymptotic to 2 V log V by Riemann-von Mangoldt. Orthogonally
projecting the all-ones vector onto the span of these rows preserves
(6) and cannot increase its norm; the true rotated form changes only
by O_A(V^(-A)). This is a near-nullspace result for the full kernel,
not a claim that all ones has a small projection. The residual signed
criterion remains that (6) at x=y=1 sum to O(lambda^2) over the shells,
since sum_V l << lambda^2 and the discarded analytical errors are paid.

SignedModes.lean proves TriangleSignedModes.signed_mixed_vanishing:
for arbitrary finite row/index sets and real entries as above, evaluating
the real kernel sum after adding any two row-null perturbations gives
exactly (6) for the original inputs. The kernel factors and interchange
of sums are proved there, not assumed. Setting both perturbations to
zero gives (6); taking one unperturbed input zero gives mixed vanishing.
The complex construction, truncation, rank count, analytic estimates and
unresolved bound are outside that finite Lean declaration.

