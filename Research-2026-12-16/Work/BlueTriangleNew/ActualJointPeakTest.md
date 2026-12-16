# True large values: joint splitting by conductor-height and zero strip

Paper result under ordinary RH, not GRH, on the original P of
BlueMirrorAssembly. Let
       beta0=(43+sqrt(217))/64,   c0=1/2+beta0/3 < .8007.
For any fixed epsilon>0 we obtain on the whole middle support
       int_{|P|>X^(c0+epsilon)} |P(alpha)|^2 d alpha/alpha
                    <<_epsilon X log^2 X.                        (1)
Equivalently this entire part of the signed sum may be removed.
The cutoff does not assert a pointwise bound at rational peaks,
nor give the target on the smaller amplitudes.

## 1. Inputs and the two tests

Use ActualPrimeMajorArcs with R=X^.4. On the complementary
minor arcs outside 0<alpha<=2R/X, Vaughan gives O(X^.8 L^4).
In the central interval ordinary RH gives
    |P(alpha)| << L^C sqrt(X(1+X alpha)).
Indeed in the smoothed explicit formula at conductor 1 use the
pointwise Mellin estimates of ActualPrimePeakTest with h=X alpha:
the O((1+|h|)L) low zeros each cost O(sqrt X L^C/sqrt(1+|h|))
and above 100(1+|h|) use repeated integrations in log x and
unit counting. The continuous pole term cancels the discrete
background up to O((1+|h|)L^C) by the first derivative bound
for the Riemann sum, which suffices in this interval.
This part is below the threshold in (1).

On U put alpha=a/q+h/X and s=log_X(q(1+|h|)).
Thus 0<=s<=.4+o(1). The induced Gauss expansion on these
noncentral arcs has error O(R L^C) as in ActualPrimePeakTest.
The primitive explicit formula can initially retain all zeros
up to X^(.4+u)/r for each conductor r|q, where u>0 is small.
One may instead use any fixed height X^t/r with
t>=s+u in the relevant partial region, with negligible error,
by nonstationary phase. The pole is paid as a separate term
by the two coprimality rebates of ActualPrimeMajorArcs section 3,
since the normalized pole has bounded L2(dh) norm at r=1.
All bounds below are for the remainder from nontrivial zeros.

(a) Pointwise. The zeros with beta<=.8 cost O_u(X^(.8+O(u)))
on every arc by ActualPrimePeakTest section 2. For a fixed
strip of width <=u inside [.8,1], centered at or adjacent
to beta, Jutila (1.7) on the common modulus q gives a bound
  <<_u X^(J(beta,s)+O(u)),   J(beta,s)=beta+(1.5-2 beta)s.       (2)
Indeed each zero has the factor (q(1+|h|))^(-1/2) from the
induced Gauss bound and the physical Mellin transform, while
the combined zero count to height (1+|h|)X^u uses the exponent
(2+u)(1-beta+O(u)). Powers of logs are absorbed. This estimate
is for actual zeros; a multiplicity factor O(L) is harmless here.

(b) Energy. Define for .8<=beta<=1
  A(beta)=min(4, 3(4 beta-1)/(4(4 beta-3)(2 beta-1))),
  S(beta)=2/(A(beta)+2).
For a strip [b,b'] inside [.8,1] and on any subregion with
   s<=s1<S(b),                                                   (3)
its entire energy in the measure of (1) costs O(X L^2).
Here the constant may depend on the fixed gap. To prove this
take a fixed t strictly between s1 and S(b), with enough
room for the height cutoff, and use Q=X^t (q<=Q). The
fixed-modulus high-zero exponent at height Q/r remains 2+e
by Jutila (1.7). The combined conductor exponent is A(b)+e:
use Jutila (1.8) if A(b)=4, otherwise J. Pintz, Some new
density theorems for Dirichlet L-functions, published version
https://www.impan.pl/shop/en/publication/transaction/download/product/113108
Corollary 1, (2.10), p.233, as in MirrorFourthRight section 1.
Specifically its two exponents at sigma>=b are up to e
  a=3(4sigma-1)/(4(4sigma-3)(2sigma-1)), c=3/(2(4sigma-3)).
Both decrease and a>=c. For r<=Q split into a sufficiently
large but fixed number k of exponent groups Q^((i-1)/k)<r
<=Q^(i/k), including r=1 in the first, at heights
max(3,Q^((k+1-i)/k)). This costs at most a+c/k. Multiplicity,
if required, is <=O(1+(1-sigma)log Q), absorbed into the e
allowance: evaluate the positive real-part sum from the
completed logarithmic derivative at real part 1+(1-sigma)
and the zero ordinate, using the Euler bound there and
Stirling. See MirrorFourthRight for this argument.

Apply ActualConductorAmplification sections 1 and 3 to this
strip, extending squared integrals in h before expanding so
that conductors use their full intervals. For 1-beta in
[j/L,(j+1)/L), use sigma=max(b,1-(j+1)/L) in both counts.
The squared gcd norm then costs
      << exp((-2+(2+A(b)+O(e))t)j).
The sum of square roots converges by (3), proving the energy
test. The support-size version of the gcd trace estimate
is important on the far-right strips. No factor counting
dyadic height bands is incurred.

## 2. Compatibility and finite partition

For all .8<=beta<=1,
                    J(beta,S(beta)) <= c0.                       (4)
For beta<=beta0 one has A=4 and J(beta,1/3)=.5+beta/3.
The transition is exactly 128 beta^2-172 beta+51=0 at the
larger root beta0. For beta>=beta0 multiply J(beta,S)-c0
by the positive 64 beta^2-68 beta+21 to obtain
 -64 beta^3+(188-64 c0) beta^2+(-147+68 c0) beta+36-21 c0.
It vanishes at beta0. Its second derivative is negative
through [.902,1], and its first derivative at .902 is <-2
using .8006<c0<.8007. Thus (4) follows.

Partition [.8,1] into finitely many fixed intervals [b,b']
of length <=u, assigning shared endpoints just once. For
each use the energy test on s<=S(b)-3u with t=S(b)-u.
On the rest use (2): since J decreases in s and both J
and S are uniformly Lipschitz on these compact ranges, (4)
bounds the pointwise exponent by c0+O(u). The finitely
many strips depend only on epsilon after choosing u small
enough. Thus outside the amplitudes already covered by the
minor and central tests, on the exceptional set of (1) the
total of all pointwise-deleted pieces is <|P|/2. Cauchy over
the finite energy pieces and the pole proves (1). The
argument works for any fixed smooth subwindow away from zero
as well. It neither proves that all major arcs with theta=.4
are negligible nor controls the remaining diffuse contribution.
