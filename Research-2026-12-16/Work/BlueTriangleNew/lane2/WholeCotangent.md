# Whole signed cotangent sampling with arbitrary denominator selectors

Paper theorem. This complements lane1/ReflectedUnitPair.md. Here the period
can be unrelated to the center; the result is for the actual signed
Fourier pairing, and applies to ANY selected denominators simultaneously,
not merely the family of all divisors of a single divisor of N.

Let L=1+log N, N a large integer, 4N≤H≤8N any integer. Fix a real smooth
η supported on [0,2] in the half-line, equal to 1 on [0,1].
Let e(x)=exp(2πix), f(n)=(Λ(n)−1)η(n/N) for n≥1, and write
 F(t)=∑ f(n)e(nt),     M=N∫₀² η(x)dx,       P_q=M μ(q)/φ(q).
For every q|H, q>1 and 1≤a<q coprime to q put R_{q,a}=F(a/q)−P_q.
Define, with a summed on these units,
 B_q(U,V)= i/(2H) ∑_a cot(πa/q)e(−Na/q) U_{q,a} V_{q,a}.
P and F in this notation mean P_q and F(a/q). Each B_q below is real.

Under ordinary RH, for each fixed A>0,
 ∑_{q|H,q>1} |B_q(P,R)| ≪_A N/L^A.                                     (1)
Under Dirichlet GRH the right side can be replaced by O_ε(N^{5/6+ε}).
The absolute value is AFTER summing the signed numerators. Furthermore
 ∑_{q|H,q>1} |B_q(P,P)| ≪ N log(2L),                                     (2)
unconditionally; each term vanishes identically for H=4N. Thus for any
real coefficients |b_q|≤1, replacing F,F by R,R on the selected samples
in ∑ b_q B_q(F,F) costs just ∑ b_q B_q(P,P) plus the error of (1).
This includes selecting arbitrary denominator sets, and the omitted
q can retain their original F,F. Under Dirichlet GRH also
 ∑_{1<q|H, q≤Q} |B_q(R,R)| ≪_ε Q² N^ε   (2≤Q≤√N).                       (3)
In particular q≤N^{1/2−δ} are wholly affordable with power saving for
fixed δ>0. No estimate on the remaining R,R is asserted.

## 1. Why the sample grid is exact and why its signs matter

Write S(x)=1/2−{x} off the integers, and S=0 at integers. For
r=n+m−N on this support |r|<H, so the half-boundary triangle weight
is exactly 1/2−r/H−S(r/H). The finite DFT of S(r/H), with negative
exponential and normalization 1/H, is zero for k=0, and
−i cot(πk/H)/(2H) otherwise, by a geometric derivative. Under RH
∑ f(n)=O(√N), ∑ n f(n)=O(N^{3/2}) by partial summation and
Cramér's mean square (or MicrolocalRH with bounded frequencies).
Thus the affine part costs O(N); grouping nonzero k/H in lowest
terms gives
 tri(N)= (1/2)∑_{n+m=N} f(n) f(m) + ∑_{1<q|H} B_q(F,F) + O(N).
The first term costs O(NL) by Chebyshev. In particular the original
target is equivalent to ∑_{1<q|H} B_q(R,R)≪NL², for ANY fixed choice
of such a period for each N. There is no averaging in N.

Möbius inversion of the same DFT gives exactly
 B_q(P,P)=−P_q²/H ∑_{d|q} μ(q/d) d S(−N/d).
Hence (2) follows from
 ∏_{p|H} (1+(1+p)/(p−1)²) ≪ H/φ(H) ≪ log(2L)
by comparison of local factors up to 1+O(p^{-2}) and Mertens' theorem.
For H=4N every squarefree q|H divides 2N and S(−N/d)=0 for d|q.
No symmetry of the uncentered F is postulated.

## 2. Large denominators and primitive conductor control

For q>N^{2/3} evaluate the full kernel before taking absolute values:
 B_q(P,F)=−P_q/H ∑_{d|q} μ(q/d)d ∑_n f(n) S((n−N)/d).
The inner sum costs O(√N L²(1+N/d)) by RH partial summation, including
all jumps. Therefore the B_q(P,F) total is ≪_ε N^{5/6+ε}, using
τ(H)≪_ε N^ε. In this range even the B_q(P,P) total is ≪_ε N^{1/3+ε}
by the exact divisor formula. This is the step that a sign-blind
bound for individual samples does not furnish.

For q≤N^{2/3} use ∑_a |cot(πa/q)|≪qL, so
 |B_q(P,R)|≪ L (q/φ(q)) max_a |R_{q,a}|.
Under GRH, expansion of the additive phase on units and the smooth
explicit formula at zero frequency (OptionalGRHArcs §1 or partial
summation of the GRH character PNT) give uniformly
 max_a |R_{q,a}| ≪ √(qN)L² + q + L².
In detail, an inducing primitive character of conductor d has Gauss
coefficient of modulus at most √d/φ(q); the principal pole is exactly
P_q. Omitted prime powers on nonunits cost O(L²), the smooth
unweighted sum is O(q), and induced-vs-primitive differences can
equivalently be charged on each character before summing. This proves
(1) under GRH, and (3) follows from the same bound multiplied in square
by O(qL/H).

## 3. Ordinary RH suffices for logarithmic saving

For N^.01<q≤N^{2/3} the standard Vaughan bound
 (N/√q+√(Nq)+N^.8)L⁴
for the Λ sum applies by partial summation (see Tao
https://arxiv.org/pdf/1201.6656 §1, also lane1/ReflectedUnitPair §2).
The unweighted sum and P_q are ≪q and ≪N/φ(q), respectively.
This range saves a fixed power even after τ(H) and log factors.

For q≤Q=N^.01 put C_d=∑_{χ primitive mod d}|∑ Λ(n)χ(n)η(n/N)|,
d>1. Then ∑_{1<d≤Q} C_d≪N by the proof of (6) in
lane1/ReflectedUnitPair §3, with all nonprincipal primitive characters,
not just odd ones. Indeed the parity restriction there served only to
exclude the pole. Here d>1 excludes it. Insert the same lower transition
from 3/2 to 2 and use η(n/N) as the upper cutoff; no upper smoothing
error occurs. Above height T=N^.1 the explicit-formula cost is
≪ Q² N^{1+.06j} T^{1−j} L with j=12, the low zeros with β≤.8 cost
≪Q²TL N^.8, and for β>.8 the primitive density bound
≪(Q²T)^{2.1(1−σ)} in β>σ gives O(N) after geometric summation
(Thorner–Zaman https://arxiv.org/pdf/1906.07717 (1.6)).
Exceptional real characters are included.

The principal pole-subtracted part and the elementary errors in all
these small denominators give power savings by ordinary RH and the
same Gauss expansion. For the nonprincipal part it therefore suffices
to bound
 L ∑_{1<q|H, q≤Q} q/φ(q)² ∑_{1<d|q} √d C_d
 ≪ L (H/φ(H))³ ∑_{1<d≤Q} C_d/√d,
since ∑_{q|H, d|q}1/q≤(H/φ(H))/d. For d>L^{2A+10} this is within
(1) by the preceding total. For smaller d use Siegel–Walfisz for
each nonprincipal character with any fixed logarithmic saving,
and partial summation (the part n<√N is trivial). This proves (1),
with ineffective constants in this last version.

The theorem removes the coherent polar component on the full grid,
including the cases q not dividing N and thus not purely odd
character sums. It does not allow removing arbitrary individual
numerators inside a chosen denominator, or replacing the residual
signed cotangent sum by its absolute energy without further work.
