# Direct signed bridge: a sharp triangle, all retained shells, and the entire same-base term

This is a paper argument under ordinary RH. It uses the signed central
triangle, not a norm hypothesis on all zeros. The end ranges overlap
ReflectionArea section 2; the new form preserves the actual signed additive
Fourier integral with a variable Vaughan threshold on every remaining shell.
It also sums *all* common-base prime-power pairs before taking absolute
values. Bounds here are not a completed Lean proof.

## 1. Exact endpoint and a local one-sided estimate

Set L=log(2N), e(t)=exp(2 pi i t), f(n)=Lambda(n)-1 on positive integers.
Let theta on [0,infinity) equal 1 through 1, vanish from 2, and decrease
smoothly, Gevrey-2. For instance integrate and normalize the bump
exp(-1/(x-1)-1/(2-x)) on (1,2), extended by zero. Its derivatives of
order k are at most C^(k+1)(k!)^2 by Cauchy's formula on a circle of
radius c times the distance to the boundary, followed by optimizing
d^(-k)exp(-c'/d). Set b(u)=theta(u)-theta(2u). Thus b is supported in
[1/2,2], and theta(n/N)=sum_{j>=0} b(n/X_j), X_j=N/2^j. All sums on
positive integers are finite. Write
 S(alpha)=sum_{n>=1} f(n) theta(n/N) e(n alpha),  G(alpha)=e(-N alpha)S(alpha)^2.
The original ordered inclusive triangle Q_N equals
 (1/2) G(0) + PV integral_{-1/2}^{1/2} G(alpha)/(1-e(alpha)) d alpha.
Indeed the convolution can never contain an index >N at a retained
coefficient. For the monomial e(k alpha), the principal value integral
is 1/2 for k<=0 and -1/2 for k>=1: at k=0 take the symmetric average,
and the difference between k+1 and k is -1_{k=0}. This includes k=0
at full weight. Replacing the kernel by -1/(2 pi i alpha) costs O(N L)
by its bounded difference and Parseval, since sum_{n<=2N} |f(n)|^2
is O(N L) by Chebyshev.

For each scale X=X_j>=1/2, let S_X use b(n/X) in place of theta.
For M>=1 and 2M/N<=1/2,
 (N/M) integral_{M/(2N)<=|alpha|<=2M/N} |S_X(alpha)|^2 d alpha
   << X log^2(2+MX/N).                                           (1)
For |alpha|<=2/N, S_X=O(sqrt X), S'_X=O(X^(3/2)).
Here is a proof. For bounded X use the finite sum. Otherwise set
t=X alpha, R=MX/N. The smooth explicit formula under RH for Lambda
minus the continuous density gives
 -sqrt X sum_gamma X^(i gamma)
   integral b(u)u^(-1/2+i gamma)e(tu)du + O(1)
for S_X: the trivial-zero density O(x^-3) on the support is harmless,
and the continuous density minus the integer background is O(1) by
Poisson for |alpha|<=1/2. For bounded t repeated integration by parts
and the unit-interval zero count O(log(2+|gamma|)) give the claim,
including the derivative on changing b(u) to 2 pi i u b(u). If R>=1
keep |gamma|<=100R. The other integrals are O_B(|gamma|^-B) by
nonstationary phase. Extend the remaining squared integral to all
real t and apply ordinary Plancherel. The resulting integral, after
the change u=exp(v), is the local squared norm of the finite zero sum
with weight |b(exp v)|^2. Its Fourier transform decays quadratically;
the double sum is O(R log^2(2R)) by the unit zero count, counting
multiplicity. Divide by R and restore X. This proves (1).

Consequently G(0)=O(N), and the PV part at |alpha|<=2/N with an even
smooth cutoff costs O(N): subtract G(0), since G'=O(N^2) there.

## 2. End ranges and the physical cut

Use m=N alpha, M positive dyadic, and the even partition b(|m|/M)
summing to 1 for m nonzero. Set T=exp(L^(2/3)), H=N/M. The sum with
M<1 is an even cutoff inside |m|<=2. For 1<=M<=T, Minkowski and (1)
give O(N log^2(2M)) per shell against d alpha/|alpha|, hence O(N L^2)
in total, since log^3(2T)=O(L^2).

For H<=L^2, over all shells intersecting |alpha|<=1/2, the absolute
cost is O(N(H+L)) per shell. For bounded H use Parseval. Otherwise take
h=floor(H/8). The first h frequencies of the Dirichlet kernel
sum_{r=0}^{h-1}e(r alpha) have sum of magnitude >>h on |alpha|<=2/H.
Thus the integral of |S|^2 there is bounded by
 h^(-2) times a constant times sum_i |sum_{i-h<n<=i} f(n)theta(n/N)|^2.
The diagonal costs O(h N L); for distinct n,n+d use |f|<=Lambda+1
and the elementary shifted sieve of lane2/MicrolocalHigh section 1,
sum_{n<=2N} Lambda(n)Lambda(n+d) << N prod_{p|d}(1-1/p)^(-2),
whose arithmetic factor has bounded average. This costs O(N h^2)
before division by h^2. Multiplying by H proves the shell bound,
and the dyadic total is O(N L^2). This includes the two outermost
partial frequency shells. No sharp cutoff in n is used here.

For the remaining T<M<N/L^2, keep only X_j>=N/L^2, and denote the
resulting nonnegative physical mask by w(n), bounded by 1. This is a
smooth cut at the lower endpoint, not a removal of the background -1.
By (1) and geometric summation, the deleted part, in normalized shell
L2 norm (N/M times the integral under the square root), is
O(sqrt N log(2M)/L); the full and kept parts are O(sqrt N log(2M)).
Factoring the difference of squares gives a cost O(N L) per shell,
hence O(N L^2) in all, including both crossed terms. The upper
extension through 2N in w is deliberate: the exact sharp Fourier
identity already accounted for all extra coefficients before any
shell was dropped.

## 3. Uniform Vaughan transfer, even for subpower heights

On each retained shell allow arbitrary real cutoffs U,V>=1 with
UV<=H/4 (integer floors in the arithmetic coefficients). Use the
exact I,T_II of SharpVaughanEdges.md on the entire support of w.
Here n>=N/(2L^2)>V, so the short Lambda correction vanishes. We claim
 sum_n I(n) w(n) e(n alpha) = O_A(N^(-A))                         (2)
for every fixed A, uniformly over the shells and allowed cutoffs.
For mu_{<=U}*log and mu_{<=U}*Lambda_{<=V}*1, every free multiple
has modulus d<=UV, and the term -1 has modulus 1. On a physical
scale X, split log j=log(X/d)+log(dj/X). The common profiles b(u)
and b(u)log u have Fourier decay C exp(-c sqrt(|xi|)): integrate by
parts k times and choose k a small multiple of sqrt(|xi|); multiplying
by log u on [1/2,2] preserves the Gevrey bounds. The Poisson aliases
have arguments X(k/d-alpha), k integral, with prefactor X/d.
At k=0 the magnitude of the argument is >=M/(2L^2), while for k!=0
it is >=X|k|/(2d)>=2M|k|/L^2 since |d alpha|<=1/2.
Accordingly their entire sum, even with a fixed polynomial loss,
is bounded by a fixed polynomial in N times exp(-c' sqrt(M)/L).
This is rapidly small as M>exp(L^(2/3)); specifically
sqrt(M)/L^2 tends to infinity. All constants in the profile
estimates are absolute once theta has been fixed. No uniformity
in a fixed-power saving exponent at an endpoint is invoked.

Put Z_M(m)=sum_n T_II(n) w(n)e(mn/N). We have proved the signed
equivalence with the ORIGINAL sharp target
 Q_N = sum_{T<M<N/L^2} integral_R b(|m|/M) e(-m) Z_M(m)^2
                             *(-1/(2 pi i m)) dm + O(N L^2).        (3)
Both factors may use independent admissible cutoffs. No conjugate
is inserted. The replacement errors from (2) are negligible even
against the trivial polynomial bounds. The earlier fixed-power
shell results sometimes permit larger UV; (3) provides one uniform
range reaching both subpower ends and keeping the sharp outer weight.

## 4. Joint elimination of all common prime bases

Take U=1 and V=floor(H/4) on both sides. The exact identity
BlueProper.tail_apply is
 T_II(n)=-sum_{r|n, r<n, r>V} Lambda(r).
Thus n=ri with i>=2; write the second variable sj with j>=2.
Define the fixed real odd Schwartz kernel
 W(y)=integral_R b(|v|) e(-vy) *(-1/(2 pi i v)) dv.
After summation in (3) the arithmetic weight of each ordered tuple
is w(ri) w(sj) Lambda(r)Lambda(s) times
 C_{r,s}(d)=sum_{T<M<N/L^2; H<4 min(r,s)} W(d/H), d=N-ri-sj.
The strict inequality follows exactly from r,s>floor(H/4).
In particular C_{r,s}(0)=0. Since |W(y)|<<_B min(|y|,|y|^(-B))
for y nonzero, summation of the two geometric tails, split at H=|d|,
gives for any fixed B>0
 |C_{r,s}(d)| <<_B (1+|d|/min(r,s))^(-B).                        (4)
The additional logarithm from the number of shells is absent.

For r=p^a, s=p^b on the same prime base, put R=min(r,s), S=max(r,s).
All d are in the single progression d=N mod R. For each d the
number of pairs i,j is O(N/S), by fixing the multiplier of S and
using w supported at integers <=2N. Summing (4) along this progression
with B=2 therefore gives O(N/S) for the fixed base powers before their
logarithmic weights. Summing the absolute values AFTER combining
shells costs at most
 C N sum_{p<=2N} (log p)^2 sum_{k>=1}(2k-1)/p^k
   << N sum_{p<=2N}(log p)^2/p << N L^2
by Chebyshev on dyadic blocks. The part with max(a,b)>=2 costs O(N).
This applies also to very small base primes and coincident powers.
It does not require a reciprocal phase bound with a polynomial
relation between the prime scale and the frequency.

The remaining necessary-and-sufficient estimate up to O(N L^2) is
the signed bound on the above physical sum with (r,s)=1, r,s prime
powers, i,j>=2, and the SAME weight C_{r,s}(N-ri-sj). The integers
i,j need not be coprime. Equation (4) taken absolutely on these
distinct-base pairs is not enough. This residual, and its complete
Lean formalization, remain open.

## 5. Removing every higher prime power, including mixed bases

In (3) keep U=1, V=floor(H/4). Write Z_M=Z_M^p+Z_M^q for the proper
divisor expansion, splitting the divisor r into primes and higher
prime powers. There is NO restriction on the cofactor except i>=2.
The square of the prime-only term can replace Z_M^2 at total cost
o(N L^2). This reduction is independent of section 4.

We give details to ensure uniformity even when M or H is subpolynomial.
For X among the retained scales, let R=M X/N, so
R>=exp(L^(2/3))/L^2. On a dyadic shell in m use the normalized norm
||Y||_M^2=(1/M) integral_{M/2<=|m|<=2M} |Y(m)|^2 dm.
We claim for its single-X contribution
 ||Z_{M,X}^q||_M << sqrt(X) L [
    (log(2H))^(1/4) H^(-1/8) + L^(5/4) R^(-1/4) ].               (5)
In particular the right side is o(sqrt(X)L) uniformly and the first
bracket term is geometrically summable in H.

In Mellin coordinates for the n sum, put
 P(s)=sum_{H/4<p^a<=2N, a>=2} log(p) p^(-a s).
The Dirichlet series for the negative of our coefficient is precisely
(zeta(s)-1)P(s), since the other factor runs over integers i>=2.
The upper cutoff 2N on the prime powers is exact on the given support.
Especially there is NO Mobius or inverse-zeta factor in this series.
Use Mellin inversion on Re s=2 for b(u)e(mXu/N), with the scale
factor X^s, and shift to Re s=1/2. The only pole at one costs at most
O(X exp(-c sqrt R)) by the Fourier decay in section 3 and P(1)=O(1).
On the critical line |P|<<L by Chebyshev. For |t| outside
[cR,CR] in absolute value with sufficiently wide fixed margins,
the Mellin transform is O_B((R+|t|)^(-B)) by repeated integration
by parts in log u. Polynomial bounds for zeta on the line therefore
give error O_B(sqrt(X)L R^(-B)) for arbitrary B, after renaming.
The pole estimate is negligible since sqrt(R)/L tends to infinity.
No truncation of the n-side zeta series on the critical line is made.

For the comparable-height part let
 W(t)=1_{cR<=|t|<=CR}(zeta(1/2+it)-1)P(1/2+it) X^(it).
Apart from sqrt(X)/(2 pi) and a sign, the truncated sum is the
ordinary Fourier transform at -mX/N of
 b(u) u^(-1/2) integral W(t) u^(it)dt.
Plancherel first in mX/N then in log u bounds its normalized squared
norm by C X/R times integral |W(t)|^2 dt.

For the squares with Y<=p<2Y (dyadic, arbitrary partial endpoints),
Y>>sqrt H, the prime polynomial log(p)p^(-1-2it) summed over p
has supremum O(1) by Chebyshev. Its squared norm on the height
interval with normalizing measure dt/R is
 << log(2Y)(1/Y+1/R).
Indeed a smooth majorant of the interval gives a matrix bounded by
C(1+R |log(p/q)|)^(-2), with row sums O(1+Y/R) even among integers;
the coefficient squared sum is O(log(2Y)/Y). Thus its normalized
L4 norm is O((log(2Y))^(1/4)(Y^(-1/4)+R^(-1/4)) by the supremum.
Sum the first term geometrically starting at Y>>sqrt H, and the
second over O(L) blocks. For a>=3 the entire polynomial has supremum
O(H^(-1/6)): primes p>(H/4)^(1/3) give a geometric sum dominated
by the cube tail by Chebyshev, while smaller primes contribute
O(H^(-1/2)) per prime before multiplying by log p, by starting at
the first admissible power and summing geometrically.
This yields the bracket in (5) as an upper bound for normalized
||P||_4. The classical fourth moment integral_0^T |zeta(1/2+it)|^4 dt
<< T log^4(2T) gives normalized ||zeta-1||_4 << L. This input can
also be taken from Harper's RH moment theorem at k=2,
https://arxiv.org/abs/1305.4618 . Holder proves (5).

Finally sum sqrt(X) geometrically over all retained X; the second
term in the bracket remains negligible after O(L) frequency shells
since R>=exp(L^(2/3))/L^2. The full ||Z_M||_M is O(sqrt N L) by
(1) and (2). In the difference of squares use Z_M^q (2 Z_M-Z_M^q)
and Cauchy. The bounded shell profiles cost only a constant factor.
Since H>L^2, the sum of (log(2H))^(1/4) H^(-1/8) over dyadic H
is O((log(2L))^(1/4)L^(-1/4)), proving the asserted little-oh.
After this replacement apply section 4 to the same-prime terms alone.
Only DISTINCT PRIMES r,s remain, with i,j>=2 unrestricted and the
same signed kernel C_{r,s}. Neither an assumed pair-correlation law
nor an estimate for the entire remaining sum has been used.

