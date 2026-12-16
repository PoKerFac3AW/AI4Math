# Uniform sparse version of FourthSampling with power-saving bad set

Paper supplement to MirrorFourthSampling (MFS). Ordinary RH, with
the same zero-density inputs plus Pintz, published version cited
below. Now for ANY fixed 39/59<r<1 in MFS one may take U>=X^r
and the exceptional proportion is O_r(X^(-c)) for some c=c(r)>0.
The removed part still has RMS O_r(X log^2 X); the low band and
the prescribed center are NOT estimated by this result.

Use the MFS notation, put nu=1-r<20/59 and choose
  theta0=.27,     max(theta0,nu)<theta<20/59.
The deterministic core theta0 and complementary minor arcs are
as before. The latter save a power in sampled mean square before
rounding because r+theta>1. Only the extra major arcs need work.

## 1. Far-right zeros are deterministic

In the original induced Gauss expansion of APA keep separately
the pole and the zeros of real part >=.92. This part F_1 costs
O(X L^2) in absolute energy d alpha/alpha over ALL the larger
arcs. Here and below the expansion can truncate at height
X^(theta+epsilon)/d for each primitive conductor d, with epsilon
a sufficiently small fixed positive number.

Indeed for sigma>=.92 let delta=1-sigma. By J. Pintz, Some new
density theorems for Dirichlet L-functions, published edition,
https://www.impan.pl/shop/en/publication/transaction/download/product/113108
Corollary 1 (2.10), the exponents on modulus and height in the
full primitive count, before multiplying by delta, can be taken
arbitrarily close to
   a=3(4 sigma-1)/(4(4 sigma-3)(2 sigma-1)),   b=3/(2(4 sigma-3)).
For the fixed modulus both exponents are b. At sigma=.92 one has
a+b<5.73, and both decrease on [.92,1). For Q=X^(theta+epsilon)
group d<=Q into a sufficiently large FIXED number of intervals
Q^((i-1)/k)<d<=Q^(i/k), with 1 included, and use height
max(3,Q^((k+1-i)/k)). Since a>=b, the exponent cost for the
all-moduli count is at most a+b/k+o_e(1), where o_e(1) denotes
a constant made arbitrarily small by the density theorem's free
parameter. For fixed d use height max(3,Q/d). Thus the product
of the two counts (global and maximum at one modulus) costs
O(Q^(5.8 delta)) uniformly. If the density result is read for
distinct zeros, multiplicity costs at most O(1+delta log Q)
for each zero, which is absorbed by this same slack. To see it,
at real part 1+delta and the zero's ordinate use the positive
real-part sum over zeros from the completed logarithmic derivative:
its size is O(log(3Q)+1/delta) by the gamma term, Euler product
majorized by -zeta'/zeta(1+delta), and the possible pole. The
individual zero contributes at least 1/(2 delta) per occurrence.

In ACA section 3 apply the sparse gcd norm estimate to this
vector on each strip j/L<=1-beta<(j+1)/L, with lower endpoint
max(.92,1-(j+1)/L). The squared cost in that norm is
O(exp(-2j) Q^(5.85(j+1)/L)), summable even after taking roots
because 5.85*(20/59)<2. Hence the stated energy by the two
Euler rebates of ACA, including the pole. This estimate is on
the original zero transforms using Plancherel, not the pointwise
stationary-phase envelope.

## 2. Localizing all remaining heights

Set F_2=P-F_1 on the extra arcs, including the errors. Partition
them into O(L) pieces D<=q(1+|h|)<2D for doubled D, and put
v=log D/log X. Thus .27-O(1/L)<=v<=theta+O(1/L). For F_2 in
one piece retain only heights <=Q_D/d where Q_D=2D X^epsilon,
or the original cutoff if it is lower. This loses O(X^-10):
q>=d implies Q_D/d >= X^epsilon(1+|h|), and integration by
parts and the unit zero count work as in APA. Constants and
any fixed number of log powers here may depend on epsilon.

Use section 1 of MFS with Q_D in place of Q. We give exponent
bookkeeping explicitly. For a narrow fixed beta strip with
lower endpoint sigma, put delta=1-sigma. In either weighted
fourth integral of MFS section 2, the fourth-norm sum there
now has bound
             X^((-4+c v)delta+O(epsilon+width)),
where c=10 for .8<=sigma<.92 and c=59/5 for .5<sigma<.8.
Use disjoint strips on each of these two ranges so they do
not cross .8. All fixed log powers and the small free density
parameters are absorbed by O(epsilon); the width loss arises
only from X^(beta-1). For beta<=.5+width use instead
X^(-2+5v+O(epsilon+width)) by the elementary counts.

For p=1 in the weighted integral the extra 1/R0 of MFS may
be replaced by 1/D since q(1+|h|)>=D. Thus by the MUS sampling
inequality at unrounded centers the normalized squared cost
(after dividing by X^2) adds only the exponent max(0,nu-v)
and log powers. This is a strict power saving:
* For c=59/5 and delta>=.2, the function
    (-4+c v)delta+max(0,nu-v)
  is increasing in v, and negative at theta since theta>nu.
  The same reasoning applies to -2+5v in the lowest strip.
* For c=10 take delta=.08, the worst case since 10 theta<4.
  The displayed function is convex, so it suffices to test the
  endpoints .27 and theta. At .27 it is at most
       -.08*(4-2.7)+max(0,20/59-.27)<0,
  and at theta it is negative as well.

Fix all parameter losses sufficiently small depending on the
strict margins. Summing strips, pieces and shells still saves
a power. The additive errors O(R L^C) have this property already
from MFS section 2 with U>=X^r. Thus F_2^2 has power-saving
sampled second moment relative to X^2, before rounding.

## 3. Mixed term

The same sampling *upper bound* for F_1^2 is O(X^2 L^C) for p=2
but its p=1 term on an extra arc may carry the loss X^(nu-v).
Use instead the following split to keep the mixed estimate valid.
For v>=nu-O(epsilon) the loss is absorbed into the preceding
power savings by choosing epsilon sufficiently small; ordinary
Cauchy on the two weighted fourth integrals suffices.

For v<nu, the preceding estimates for F_2 hold before sampling
with exponent E=(-4+c v)delta (or E=-2+5v). Cauchy then gives
E/2+nu-v for the mixed sampled cost. For c=59/5 and delta>=.2
this is still negative: the slope in v is >=.18 so the upper
endpoint suffices. Likewise for the bottom strip. For c=10
the worst loss at delta=.08, v=.27 could now be positive.
To cover precisely this case, enlarge the deterministic core for
the F_1 and .8<=beta<.92 components up to D<=X^.32. Indeed ACA's
second-norm proof for ALL beta>=.8 applies there with Q=X^(.32+2epsilon)
since 6(.32+2epsilon)<2. Its tail above this height divided by d
is negligible by the preceding nonstationary argument. Hence on
these pieces put the entire beta>=.8 input into F_1 and only the
lower part into F_2. On the remaining pieces v>=.32-O(1/L),
the worst upper exponent of the c=10 mixed term is bounded by
  -.04*(4-3.2) + max(0,20/59-.32)<0
at the left endpoint, and is negative at theta. For F_1 itself
the unsampled fourth-integral upper bounds with the extra D
restriction follow from MFS section 2 and (3), by positivity of
its majorant. This proves the mixed estimate in every range.

Round the entire signal once at the end, as in MUS; the rounding
error is O(X L). Bound the separated deterministic part at the
real centers by its absolute energy, and use Markov on the finite
sum of the power-saving errors. This proves both assertions.

