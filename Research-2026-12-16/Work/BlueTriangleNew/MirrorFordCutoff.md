# A log-power exponent for the unrestricted common-factor cutoff

Paper argument under ordinary RH, NOT a Lean result. Use the global
choice of SharpMirrorSmoothGlobal §1 and a smooth Gevrey-2 partition
into doubled G for the gcd g. Write L=ceil(log(2X)). In the ENTIRE
middle square, before imposing any separate q,q' or lcm cut, the
combined contribution from

                   G>=exp(L^.94)                                    (1)

is O(X exp(-L^.80)). This is for sufficiently large X, not a
practical numerical threshold. In particular the full triangle
can be reduced, modulo O(X L^2), to the complementary common-factor
range of the unrestricted middle square. No estimate for G=1 or
for an arbitrary restricted sum with (1) is asserted.

The absence of hard cuts is important for the zeta moment below.
Use smooth compact Gevrey-2 doubled partitions in u,v and both
numerators a,a', with scales U,V,Y1,Y2. Work symmetrically including
equal denominators if present. Write T=X Y1/(G U); on contributing
boxes Y2 is comparable to Y1 V/U, both Y_i<<T, T>>L^8. All symbols,
normalizations and phases below are those of SharpMirrorOperator
(SMO) and SharpMirrorTriple (SMT). The initial reduction of
BlueMirrorAssembly to the square before any subdivision remains
valid by the independent average of the two denominator cutoffs.
There is no need to make the small-square or D<=X subtractions
before applying this proposition.

## 1. A uniform reciprocal estimate, using an explicit VMVT constant

Suppose log N>=.1 L^.94, N<=X^C and a parameter Q satisfies
exp(.1 L^.90)<=Q<=X^C, for any fixed C. Uniformly for intervals
I in [N,2N],

             |sum_{n in I} e(Q N/n)| <= N exp(-L^.81).             (2)

Signs and bounded positive rescalings of Q are allowed. If
lambda=log Q/log N<500, apply the last derivative argument in
MirrorLogCarrier §4 with fixed order 1100, no log twist, length
N and normalized scale Q. Its saving, before taking the fixed
root, is exp(-c L^.90), which suffices.

Otherwise k=ceil(2 lambda)>=1000, H=floor(N^.2), j=ceil(lambda)+1,
s=ceil(3 k^2 log k). Thus k=O_C(L^.06). We use Ford,
Vinogradov's integral and bounds for the Riemann zeta function,
https://arxiv.org/pdf/1910.08209 Theorem 3 (p.6), first bound.
In his convention J_{s,k}(H) counts equality of the first k power
sums of two s-tuples in [1,H]. The hypotheses 2k^2<=s and
s<=k^2(.5+log(3k^8))/2 hold for k>=1000. In particular for
K=k(k+1)/2,

      J_{s,k}(H) <= exp(O(k^3 log^2 k)) H^(2s-K+.01),             (3)

since his defect is (3/8)k^2 exp(.5-2s/k^2+1.7/k). Only this
older explicit result is used, not an asymptotic theorem with an
unspecified dependence on k.

Average translations n -> n+h, 1<=h<=H, at total cost O(H)
in the original sum. The Taylor polynomial of Q N/(n+h) has
coefficients alpha_i(n)=(-1)^i Q N/n^(i+1); truncating at k
costs O(Q (H/N)^(k+1)) per term, at most O(N^-10).
Write S_n=sum_{h<=H} e(sum_{1<=i<=k} alpha_i(n) h^i).
Expanding sum_{n in I}|S_n|^(2s) gives the scalar product of
the representation numbers c(d) of differences of the two
power-sum vectors with

              B(d)=sum_{n in I} e(sum_i alpha_i(n)d_i),
                       |d_i|<=s H^i.

For each d, c(d)<=J_{s,k}(H) by Cauchy, while sum c(d)=H^(2s).
Also

              sum_d |B(d)|^2 << exp(O(k log k)) H^K N.             (4)

Indeed for n=n' count the box. For n unequal expand the square
and sum the j-th coordinate geometrically. The values alpha_j(n)
have size <=N^-1, and consecutive differences in modulus are
>=N^-4 by the derivative formula, since j<=lambda+2 and
2^(j+2)<<N. Thus the j-coordinate costs O(N^4), whereas H^j
exceeds N^6. The other coordinates cost at most 3s H^i each.
Summing over n,n' proves (4). Cauchy, (3) and (4) now give

       sum_{n in I} |S_n|^(2s)
          << H^(2s) N^(.5) H^.005 exp(O(k^3 log^2 k))
          <= H^(2s) N^.6.

After Holder the relative saving is at least N^(.2/s), apart
from the negligible translation and Taylor errors. Since
log N/s >>_C L^.82/log L, (2) follows. A bounded number of
doubled intervals or fixed multiples in their scales are harmless.

## 2. The two frequency regimes and support conventions

Set sigma=1/2+epsilon, epsilon=L^(-.21). On this line both zeta
and its reciprocal satisfy the crude uniform bound

   exp(O((1+log(2+|t|)) log L)).                                   (5)

For example on 1/2<=Re s<=2 use the classical partial fraction
expansion for zeta'/zeta over zeros within unit height with error
O(log(2+|t|)), away from the pole. Under RH integrate horizontally
from 2 to sigma; each of the O(log(2+|t|)) nearby zeros costs
O(1+log(1/epsilon)). In bounded height use compactness away from
the pole and factor out the finitely many zeros. This bound is for
the final line, not for zeta at its pole. For tail estimates at
arbitrary height it gives polynomial growth with exponent O(log L).

For T<=exp(L^.90) use SMT §§1-3 with no sharp cuts at all.
In particular the pole of the g series at 1 is removed by its
Gevrey integration-by-parts argument, giving arbitrary inverse
powers since T>>L^8. Conditions P>8 and (GU)^2 large used in SMT
to remove physical cuts are unnecessary: no cuts were imposed.
On the three shifted lines the arithmetic product, before
summing the numerators, has size
  <= exp(O(sqrt(L)+log L)) times the three zeta or reciprocal
factors: the good-prime cost is exp(O(sum_p p^(-1-2epsilon)))
and primes dividing a a' m1 m2 cost at most exp(O(sqrt(L)))
by ordering them. Since A_i=a_i/Y_i stay in compact positive
intervals, the Mellin transform in each normalized log coordinate
decays past T L^C1 faster than any fixed inverse power of X,
even after (5). More explicitly all partial derivatives in one
such coordinate of orders j<=L/4 are
 <= X^O(1) (C T L^C2)^j
by the Gevrey cutoffs, the finite kernels and the exponential
phases, for a fixed C2 (as in SharpMirrorSmoothGlobal §3).
Use floor(L/4) integrations in the largest frequency, choosing
C1>C2+10; this absorbs also the growth (5). On the remaining
box (5) costs exp(O(L^.90 log L)). Even absolute integration
over this box and summation over both numerators now suffice:
the bound relative to X is, by the SMO starting normalization,

   exp(O(L^.90 log L+epsilon L)) sqrt(G U V) Y1 Y2/(G V Y1)
                  << exp(O(L^.90 log L)) /sqrt(G),

using Y2 comparable to Y1 V/U and Y1,Y2<<T. This suffices by (1).

## 3. The high-frequency numerator norms

For T>=exp(L^.90) use SMO, moving u,v only. Keep smooth doubled
profiles on the two numerator scales. In SMO (3) one may choose
the following separation without high translations. The smooth
doubled profiles of u/U,v/V have log Fourier tails negligible
beyond L^C3 by Gevrey integration by parts. Remove these by
imaginary powers on u and v only, after inserting the compact
x and y envelopes of SMO. In the new coordinates gu/X and gv/X
are respectively (G U/X) A1 exp(x) and (G V/X) A2 exp(x-y/T).
Thus the two smooth logarithmic cutoff weights do not depend on
c=log(g/G) at all. Separate them as functions of log A_i+x
and log A_2+x-y/T (respectively log A1+x and log A2+x-y/T),
with fixed compact envelopes and Fourier parameters <=L^C3.
Their zeroth norms are O(L); their fixed and Gevrey derivatives
have at most log powers as in SharpMirrorSmoothGlobal. The
elementary denominator powers separate exactly. The resulting
functions on A_i are smooth doubled weights times powers with
imaginary translation <=O(L^C3). There is no additional g twist.
All frequency truncations just described are valid with an
arbitrary inverse power error by taking C3 large and first
truncating at the finite physical sums; the inserted compact
envelopes bound u,v by fixed multiples of U,V even after the
separation. The g weight stays smooth. We use the same notation
for the resulting symbol F(x,y) as SMO, allowing fixed powers
of L in its derivative bounds.

The SMO transform may now be restricted to |tau|,|omega|<=T L^C4
for fixed sufficiently large C4 by the integration-by-parts
argument of §2, before splitting its y integral. The local
arithmetic expansion in SMO §2 satisfies

    sum B(l,d1,d2) l^(-3/4) (d1 d2)^(-1/2)
                   <= exp(O(sqrt(L)+log L)),                       (6)

by the same Euler-product argument with variable epsilon
(sum_p p^(-1-epsilon)<<log L). The two reciprocal-zeta factors
are NOT included in (6). We need the following one-variable
estimate with Z=T L^C4, d|a, a comparable to Y, B=Y/d,
Y<<T and a fixed smooth doubled weight f (real powers with
bounded exponents allowed):

  integral_{|w|<=Z} |sum_{d|a} f(a/Y) (a/Y)^(i(w+b))|^2
                    |zeta(sigma+i w)|^(-2) dw
                 << T B exp(O((log L)^2)),    |b|<=C L^C3.         (7)

If nonempty B is at least a positive constant. On |w|<=L^(C3+3)
use (5) and the trivial O(B) sum bound, with B<<T. Else the
weighted polynomial is sum_n f(n/B)(n/B)^(i(w+b)). Mellin
inversion on real part 2, shifted to 1/2, bounds its fourth norm
on that outer region by

     << sqrt(B) (Z L^C)^(1/4) + O(X^-10).

Indeed the residue is B times the Mellin transform of f at
1+i(w+b), negligible by the Gevrey bound (increase C3 as needed).
On the critical line Minkowski and the classical fourth-moment
bound integral_{|t|<=H} |zeta(1/2+it)|^4 dt << H log^4(2H)
suffice, since the translated argument has size <=Z+|b|+|v|
and the Mellin weight in v decays rapidly, uniformly. The
negative fourth moment on the same outer region is <<Z L^C:
for dyadic W between sqrt(T) and 2Z use
Bui--Florea, Negative moments of the Riemann zeta-function,
https://arxiv.org/pdf/2302.07226 Theorem 1.2 (1.3), k=2.
Its lower shift requirement, a fixed power of log log W times
(log W)^(-1/4), holds since epsilon=L^(-.21) and log W>>L^.90.
In fact the very same argument applies down to W>=exp(L^.86).
Below that use (5), costing exp(O(L^.86 log L))=o(T).
Cauchy proves (7). All polynomial log translations in this proof
are controlled without invoking an estimate on a short interval
at much greater height.

## 4. The finite g operator

Apply SMO §3 with the two L2 bounds (7), including its reflection
of one frequency in the nonconjugate pairing. The remaining
supremum is exactly of the form SMO (5), with beta=0 in that
notation. Its smooth factor at fixed y has variation at most a
power of L in g/G. We claim the bound

       << G l^(-3/4) tau(m1 m2) exp(-c L^.81).                     (8)

For l>G^.1 this follows from the count G/l, since (1) gives
much more than required. Otherwise write g=l n, paying only
terms with squarefree l and (l,m1 m2)=1. Put N=G/l and expand
mu(n)^2 and (n,l m1 m2)=1 by progression steps w=[a^2,b],
b|l m1 m2. For w>N^.5, the total trivial cost is
O(tau(l m1 m2) N^.75), using the minimum of N^.5 and N/a^2
and summing a. Otherwise apply (2) to the progression n=w m,
uniformly on intervals, with length parameter N/w and reciprocal
parameter comparable to T. Since N/w>=G^.45, the hypotheses are
satisfied. Sum using sum_a 1/a^2<<1, and absorb tau(l)<<l^.25.
Abel summation handles the smooth symbol. This proves (8).

Finally the two square roots of (7) give
T sqrt(Y1 Y2/(d1 d2)) exp(O((log L)^2)), with T canceled by
the Jacobian. The y interval and smooth Fourier separations cost
powers of L. Use (6), (8), and sum tau(m1 m2) with the original
harmonic weights, at log cost. Restoring normalization exactly
as in SMO §4 gives relative to X a bound

  exp(-c L^.81 + O(L^.79 + sqrt(L) + (log L)^2))
              * G sqrt(U V Y1 Y2)/(G V Y1).

The last ratio is bounded and L^.79 comes from (UV)^epsilon.
All dyadic counts are polynomial in L. This proves the stated
estimate. The essential gain over a fixed-power partition is
both the explicit growing-order moment in §1 and the negative
fourth moment in §3. Neither is a uniform pointwise Lindelof
estimate arbitrarily close to the critical line.

