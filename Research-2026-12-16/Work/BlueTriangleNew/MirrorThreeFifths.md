# The three-fifths upper bands at stretched-exponential sampling length

Paper theorem, ordinary RH. This supersedes the sampling ranges of
MirrorUpperSampling (MUS), MirrorFourthSampling (MFS), and
MirrorFourthRight (MFR). The point is to use reciprocal cancellation
on the full physical Gram form BEFORE paying the density of the
sampling set, and to use a pointwise bound only for the lower zeros.
No assertion about the remaining low bands or a prescribed point.

Fix 3/5<r<1 and integer X large. Put L=ceil(log(2X)), A=X^(r-1),
t=exp(-1/X), and take the true tapered Mangoldt polynomial P of
BlueMirrorAssembly (BMA). For every fixed B>0 and sufficiently
large C=C(r,B), take
      U >= exp(C L^(2/3) (log L)^(1/3)),    N_u=floor(XU/u).
Over integers U<u<=2U we have
 S(N_u) = exp(N_u/X) int_{|alpha|<A}
       P(alpha)^2 e(N_u alpha)/(1-t e(-alpha)) d alpha + O_r(X L^2)     (1)
outside proportion O_{r,B}(L^(-B)); the RMS error is O_{r,B}(X L^2).
If U>=X^eta for fixed eta>0 the exceptional proportion is O(X^(-c))
for some c=c(r,eta)>0. The latter applies also to all integer
centers in [X/2,X] with no restriction to reciprocal sampling.

## 1. A Gram estimate at the actual portion one wishes to discard

Let F(y)=int G(alpha)e(y alpha) d alpha, with G square integrable
on [-1/2,1/2] and zero elsewhere. Then, D=(log U)^3/(L+log U)^2,
 E_u |F(XU/u)|^2 << exp(-c0 D) ||G||_1^2 + (L/X) ||G||_2^2,             (2)
where c0>0 is absolute. Expand the square and apply Suzuki
https://arxiv.org/pdf/1811.02556 Lemma 3 with Q=XU|alpha-beta|.
The normalized phase average is bounded by a constant times
 exp(-c0 D) + min(1,1/(X|alpha-beta|)).
Use the trivial estimate when Q<4, interpreting the minimum as
one at coincidence. The second kernel has row and column integrals
O(L/X) on the given interval, so (2) follows also for complex G
by 2|ab|<=|a|^2+|b|^2. For the complete integer interval, ordinary
Parseval gives O(1/X) ||G||_2^2 directly. Thus no separated-sample
loss X/(Uq) arises. Formula (2) applies to arbitrary measurable
subsets of the physical frequency interval.

## 2. Remove the far-right part deterministically

Use the same uniform O(X L^2) coefficient-extraction, taper, and
|alpha|>=L^(-2) bounds as in MUS. Write E for the region
 A<=|alpha|<L^(-2). Fix 1-r<theta<theta'<2/5, R=X^theta,
Q=X^theta'. Use the noncentral major arcs of ActualPrimeMajorArcs
(APA), |h|=X|alpha-a/q|<=2R/q, q<=R, with reflection, and their
induced primitive Gauss expansion as in MFS. They are disjoint for
large X. In this expansion let H denote the pole and zeros beta>=.96
with cutoff Q/d for conductor d, and put H=0 outside these arcs.
The deterministic estimate
                   int_E |H|^2/|alpha| << X L^2                            (3)
follows exactly as in MFR section 1, here with sigma>=.96:
Pintz's published Corollary 1 (2.10),
https://www.impan.pl/shop/en/publication/transaction/download/product/113108 ,
gives maximum plus total density exponents
  3/(2(4 sigma-3)) + 3(4 sigma-1)/(4(4 sigma-3)(2 sigma-1))
       <= 4.55.
The fixed grouping and multiplicity argument and sparse gcd
spectral estimate there allow 4.8 in the squared norm. Since
4.8 theta'<2, summation and APA's two Euler rebates give (3).
On the measurable subset |P|<=2|H| of E simply use (3), for
every real center. This avoids estimating any signed mixed
term by multiplying two sampled bounds.

## 3. Lower and intermediate zeros

On the rest E' of E we have |P|<=2|P-H|. Write P-H=J+K,
where J consists exactly of zeros .8<beta<.96 on the arcs with
the same cutoff Q/d (and zero elsewhere). We claim, for some
positive c1 depending on theta',
                 int_E |J|^4 / alpha^2 << X^(3-c1).                        (4)
Use the high-zero fourth estimate in MFS sections 1-2 ONLY.
For clarity, on beta strips of width 1/L with delta=1-sigma
at their left endpoint sigma>=.8, its fourth sum over q of the
normalized Gauss majorant is
    <<_e L X^(-4 delta) Q^((10+O(e))delta).
This comes from the gcd second sum L Q^((6+O(e))delta) and
the square of the maximum Q^((2+e)delta) over q: all primitive
characters with d|q and q/d~K0 induce distinct characters at q
with heights <=2K0 Q/q, so Jutila's fixed-modulus estimate
costs K0^(-1/2)(2K0 Q)^((2+e)delta), summable since delta<=.2.
The requisite Gauss envelope has (1+|h|)^(-1/2) by stationary
phase as in MFS. For the weighted fourth integral, summing
a^(-2) and integrating (1+|h|)^(-2) thus cost constants besides
X^3 and harmless log factors. Since delta>=.04 and 10 theta'<4
this saves a fixed power even after summing all strips.

The other part has for arbitrarily small fixed epsilon>0
                   |K| <<_epsilon X^(1-theta/2+epsilon).                  (5)
Outside the arcs this is Vaughan's estimate of APA, since
theta<2/5 and X|alpha|>=X^r excludes the central approximant.
On an arc put Z=q(1+|h|)<=3R. In the beta<=.8 contribution,
cut the height further to X^epsilon1 Z/d for conductor d|q,
where epsilon1>0 is sufficiently small. This loses O(X^-10)
by the APA nonstationary argument, since this height exceeds
(1+|h|) by at least X^epsilon1. Keep the lesser cutoff if needed.
The MFS pointwise bound per zero with Gauss coefficient included
is, up to log powers,
    X^beta sqrt(d)/(q sqrt(1+|h|)) <= X^beta / sqrt Z.
For beta<=.5+epsilon1 the number per d is O(X^epsilon1 Z L)
by unit counts. For the remaining beta, use strips of width
<=epsilon1 with lower bound sigma>.5 and delta=1-sigma>=.2.
Chen-Gupta-Li, https://arxiv.org/pdf/2507.08296 Theorem 1.2,
fixed modulus all-cases estimate as in ACA, bounds the count by
  <<_epsilon1 X^(O(epsilon1)) Z^((7/3)delta).
The normalized height is at least 2 for large X. The number of
divisors d costs X^epsilon1. Since Z<=3X^theta, theta<2/5,
  X^(1-delta) Z^((7/3)delta-1/2) <= X^(.8) Z^(-1/30)
for large X by taking the largest allowed value at delta=.2.
The lowest piece costs X^(.5+O(epsilon1)) sqrt Z and the APA
additive errors are O(R L^C). This proves (5). One could instead
use the older fixed-modulus exponent 12/5 with a slight change
to -1/50, as (12/5)theta<1 also suffices.

## 4. Conclusion for the unsmoothed, inclusive integer center

On E' the pointwise inequality
                 |P|^4 << |J|^4 + |K|^2 |P|^2
follows by distinguishing |J|>=|P|/4 and its complement.
The second term has weighted integral against alpha^(-2)
   << X^(2-theta+2epsilon) A^(-1) int_E |P|^2/|alpha|
   << X^(4-theta-r+2epsilon) L^3
by the BMA RH energy estimate. As theta+r>1 this saves a
power against X^3 for small epsilon. Thus with
          G=1_{E'} P^2/(1-t e(-alpha))
one has ||G||_2^2 << X^(3-c2) for some c2>0 by (4), and
||G||_1 << X L^3 by the same RH energy. Formula (2) now gives
  E_u |F(XU/u)|^2 << X^2 (L^6 exp(-c0 D) + X^(-c2) L).
For the stated choice of U, c0 D exceeds (B+10) log L for
large X; for U>=X^eta it exceeds c_eta L. Rounding changes F
by O(int |P|^2)=O(X L), uniformly by Parseval, since the phase
difference is O(|alpha|). Markov, the bounded factor exp(N_u/X),
and the deterministic parts complete (1). For integer centers
use Parseval directly in place of (2), as stated above.

