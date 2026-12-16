# Absolute compensation cannot recover the middle-gap logarithm

This is a paper result for the actual critical-strip zeros under ordinary RH.
It concerns the way a signed sum is estimated. It does not disprove the
signed bound in condition B, PCC, AH or the Goldbach target.

Write L=log T, take T large, and sum over ordered zeros with
T/2 < gamma,gamma' <= T. Each occurrence carries its analytic multiplicity;
the equivalent notation with distinct zeros uses the product of multiplicities.
Use d=gamma-gamma', I=[1/5,3/4], q(d)=1-d, and any real w.
The Fourier convention is exp(i u d). Let M be a complex multiplier, locally
absolutely continuous, for which, with H>=1 and C fixed,

  H int_I |M|^2 + H^(-1) int_I |M'|^2 <= C.                              (A)

Then, uniformly in w and in all such multipliers,

  sum_{d in I} q(d) |cos(w d) - Re(exp(i w d) M(d))|
    >= T L^2 [c - O_C((1/H + 1/log L)^(1/2))]                              (1)

for an absolute constant c>0. In particular, for any H=H(T) tending to
infinity, the left side is bounded below by a fixed positive multiple
of T L^2, for all sufficiently large T. There is no required relation
between w and T. M may depend on w and the actual zero list as long as
(A) is uniform.

## Zero counts and the raw absolute cosine

Let N(v) count the zeros up to v with multiplicity. The verified source
MGWLS.Serr_littlewood gives under RH

  N(v) = v/(2 pi) log(v/(2 pi e)) + O(log v / log log v).

The derivative of the main term is log(v/(2 pi))/(2 pi). On all intervals
inside [T/3,2T] of length l<=1 the number of zeros is therefore
O(L (l+1/log L)), including closed endpoints by a limit from outside.
For each fixed l>0 it is also >>_l L. The total shell mass is O(T L).
The lower bounds for positive fixed lengths have independent Lean checks
in BlueShortWindow. The argument below is not relying on a uniform
minimum gap or a conjectural spacing distribution.

For every integer n with [n,n+1] inside (T/2,T], take the three disjoint
windows (n+j/4,n+j/4+1/32], j=0,1,2. Each has mass between c1 L and C1 L.
Every oriented higher-minus-lower difference of a triple selected from
the windows is in [7/32,17/32], contained in I. For arbitrary phases
theta_0,theta_1,theta_2 one has

  sum_{i>j} cos^2(theta_i-theta_j)
     = (3 + |sum_j exp(2 i theta_j)|^2)/4 >= 3/4.                          (2)

Use theta_j=w gamma_j and average over the three independent windows,
normalizing each by its own mass. The sum of the three resulting normalized
pair averages is >=3/4. Undoing normalization costs only the LOWER bounds
on the window masses, since all summands are nonnegative. The windows
in different unit cells are disjoint, so q>=1/4 and |cos|>=cos^2 give

  sum_{d in I} q(d) |cos(w d)| >= c T L^2.                               (3)

This statement holds for every w, not merely one of two neighboring
frequencies. The oriented convention avoids counting a pair twice.

## Sampling a wide smoothing multiplier

Partition I into ceil(H) equal intervals J, of lengths comparable to 1/H.
On each J, by the fundamental theorem of calculus and Cauchy,

  sup_J |M|^2 <= (2/|J|) int_J |M|^2 + 2 |J| int_J |M'|^2.

Thus the sum of these suprema is O_C(1). For fixed gamma in the shell,
the number of gamma' with d in any one J is O(L(1/H+1/log L)), by the
genuine counting estimate above. Consequently

  sum_{d in I} |M(d)|^2 <<_C T L^2 (1/H + 1/log L).                       (4)

The total number of pairs in I is O(T L^2). Cauchy applied to (4)
bounds the sum of |M(d)| by O_C(T L^2 sqrt(1/H+1/log L)).
Subtract this from (3) to prove (1). It also follows that the weighted
square error has order at least T L^2, by a second Cauchy inequality.

## Covered smoothing schemes

1. A common continuous frequency average with kernel k, possibly signed
or complex, replaces exp(i w d) by exp(i w d) M(d), where
M(d)=int k(u) exp(i u d) du. Plancherel shows (A) if
H int |k|^2 + H^(-1) int u^2 |k|^2 <= C. This includes normalized Gaussian
averages of width H, translates by O(H), fixed Schwartz profiles, and
arbitrary bounded linear combinations at comparable widths (bounded
total coefficient norm). The two square moments imply k is integrable
by weighted Cauchy, so M has its continuous Fourier representative.
A translation by any amount multiplies M by a unit complex number
pointwise; (4) and (1) still hold for that translated kernel because
the proof uses only the magnitude of the multiplier after sampling.
2. For M(d)=sum_{|j|<=H} a_j exp(i j eta d) with fixed 0<c0<=eta<=C0
and sum |a_j|^2 <= C/H, periodic Parseval on enough periods covering I
proves (A), also for signed coefficients. A common shift of all
frequencies is harmless as just noted.

For the dyadic sum of condition B, restrict to shells (U,2U] with
X^(1/3) <= U <= X^(2/3); all lie in the prescribed range for large X.
Take T=2U and w=log X. The fixed interval I is then contained in the
required medium gaps. If H tends uniformly to infinity in these shells,
charging the smoothing correction in absolute value pair by pair
costs at least a constant times (log X)^3 after division by U and
summation. The allowed budget is only (log X)^2. No arithmetic structure
of the zeros can repair that particular use of the triangle inequality:
the lower bound already applies to those actual zeros. This leaves
open methods that sum signed errors before estimating, use concentrated
kernels violating (A), or exploit multiscale cancellation.

## Arbitrary fixed subintervals, then shrinking blind spots

The lower bound is not tied to I=[1/5,3/4]. Fix 0<a<b<1, replace
I by [a,b], and take an integer k>=1 with (k+1)a<kb. Choose
a/k < u < b/(k+1). Take the 2k+1 points 0,u,...,2ku and join
j to j+k modulo 2k+1. This is one odd cycle, since gcd(k,2k+1)=1;
the absolute step lengths k u and (k+1) u lie strictly in I.
Replace each point by a common sufficiently short interval about it,
so all intervals are disjoint and all edge differences still lie in I.
Repeat the pattern in disjoint cells of fixed length across (T/2,T].
For any choice of phases on an odd cycle, the sum of the absolute
cosines of edge differences is at least 1: successively use
 |sin(A+B)| <= |cos A|+|cos B| and |cos(A+B)| <= |sin A|+|cos B|,
starting from phase difference 0 and ending at an odd step with
cos(0)=1. This is Lean-checked in BlueOddPhase.odd_cycle. Averaging
over independent choices of zeros in the small intervals, as in (2),
gives (3) for the new I with a new positive constant. Each edge is
used only once and is oriented according to the higher ordinate.
For example on [1/4,1/2] five windows centered at
0,.30,.60,.90,.45 in that cyclic order work.

For a uniform version let I=[a,a+delta] remain in a fixed compact
subinterval [a0,b0] of (0,1), with delta tending to 0. Put
 k=ceil(4/delta), u=(a+delta/2)/(k+1/2).
Then both allowed steps are delta/8 or less from the midpoint, and
u is bounded above and below by positive constants times delta.
Take disjoint windows of length c0 delta with c0 sufficiently small
depending only on a0,b0; a cell of length 4 suffices. Each window
has mass comparable to delta L if delta log L tends to infinity.
The odd-cycle argument gives a lower bound c T L^2 delta^2. No
factor of k is lost because the cyclic inequality bounds the SUM
over all edges and the weights of every window are comparable.
There are O(T L^2 delta) pairs in I. If H delta>=1, the sampling
argument partitions I into ceil(H delta) pieces and gives the
same (4), with constants independent of delta. Consequently the
normalized absolute compensation cost, after division by T L^2, is

  >= c delta^2 - O_C(sqrt(delta (1/H+1/log L))).

This is >> delta^2 when delta^3/(1/H+1/log L) tends to infinity.
For REAL multipliers, an improvement is available without an L1
or derivative assumption beyond (A): on |M|<=1/2 the residual is
at least |cos(wd)|/2, and the number of pairs with |M|>1/2 is
bounded by four times (4). The sufficient condition becomes
delta^2/(1/H+1/log L) tending to infinity. For any real multiplier
uniformly o(1) on [a0,b0] (for instance a centered Gaussian),
one only needs delta log L tending to infinity, independently of H.

In particular the raw absolute middle-gap argument still fails for
a centered Gaussian after restriction to a shrinking band of width
1/sqrt(log log X) inside a fixed compact subset of (0,1), uniformly
on the indicated polynomial height shells: its cost is at least a
constant times (log X)^3 / log log X. The sharp triangle still requires
control of the signed sum, not its absolute majorant.

