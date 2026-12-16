# A single half-period sliding statistic for all moving frequencies

Status: finite analytic reduction (BlueRHWave, BlueRHHalfPeriod) and a
paper proof of its uniform success under a sine-process model. The latter
is not an estimate for actual zeta zeros. No AH or PCC assumption is
hidden in the finite reduction.

Use the ordered differences d of the zero list in (T,2T], counting every
occurrence including self-pairs. Put L=log T, w(y)=(1-|y|)_+,
Q(omega)=sum_d w(d) cos(omega d). For h>=0 define

 C_h(y)=#{d : y-h <= d < y},   E_h(c)=int w(y)|C_h(y)-c| dy.

The constant c is arbitrary, may depend on the window and the list, and
does not have to be estimated accurately if E can be bounded directly.
Take omega>=L>=8 and h=pi/omega. Then

 2 |Q(omega)|/omega <= E_h(c) + h^2 #{d: |d|<=2}.                  (1)

Indeed integrate w(y)sin(omega y) over (d,d+h]. Freezing w at d
gives (2/omega)w(d)cos(omega d), and costs <=h^2 by Lipschitz continuity,
zero for |d|>2. Subtraction of c costs exactly zero since the test is
odd. Neither a pointwise short-interval law nor individual gap pairing
is necessary. Under ordinary RH the real-zero wide_pairs bound gives
#{|d|<=2} <= K T L(1+2L), so the last term in (1) is <=48 K T.
Consequently at omega=J log 2, T=2^t and any I subset of 8<=log T<=omega,

 |sum_{t in I} Q_t(omega)/T| <= omega/2 (sum_{t in I} E_{t,h}(c_t)/T
                                          + 48 K (J+1)).

Thus for each J it suffices to prove sum E/T = O(J), not separate
pointwise bounds E=O(T). The micro-pair deletion in condition B costs
O(J^2) by BlueRHMicro.pairs. The additional outer deletion to
|d|<1-1/sqrt(L) also fits O(J^2) by BlueRHMicro.dyadic_trim. The
paper transfer to the sharp triangle is DyadicPairTriangle.md.

## A uniform stochastic result, no independence across shells

Take R=log(2T)/(2pi), M=T R. Let a unit-density sine process restricted
to (0,M] supply scaled points u, with physical differences d=(u-v)/R.
For every fixed H>0 almost surely at all sufficiently large dyadic T,

 sup_{0<=h<=H/R} E_h(M R h) = O_H(T).                            (2)

Only factorial intensities up through order four are used. See
MovingPCCWindow.md section 2 and https://arxiv.org/abs/math/0002099 for
the model and determinant convention. Let a=R h<=H. At fixed |y|<=1
the scaled difference interval B=[R y-a,R y) has length a. For the
off-diagonal statistic D_h the mean is

 int_B (M-|v|)(1-sinc(pi v)^2) dv

for large T (R+H<M). Its absolute difference from M a is at most
a(R+H)+M int_B sinc(pi v)^2 dv. After integration in y the second
term costs <= M a/R, by Tonelli and the unit integral of sinc squared.
The self-pairs contribute mean M 1_{0<y<=h}, integrated cost <= M h.
Thus integrated mean error is O_H(T), including the origin and edges.

Uniformly in y,h, Var D_h <= C_H M. In the square, two distinct indices
cost O(M a) and three cost O(M a^2), since an anchored partner lies
in an interval of length a, regardless of its distance from the anchor.
Four distinct indices give the integral against rho4-rho2 rho2, bounded
pointwise by a constant times a sum of squared cross sinc kernels, by
expanding the determinant as in MovingPCCWindow.md. Each such cross
integral costs <=M and the remaining two partner intervals each have
length <=a. The self-pair count has variance <=M by rho2<=1, so
Var C_h <= C_H M as well. Cauchy in the probability weight w(y)dy gives

 E[(int w |C_h-E C_h|)^2] <= C_H M.

Use the mesh a=k/R for 0<=k<=ceil(H R), applying the estimates with
H+1. The probability of any mesh fluctuation >T is O_H(R M/T^2)
=O_H(R^2/T), summable over dyadic T. Borel-Cantelli and monotonicity
of C_h in h imply (2): between mesh points bound the absolute error by
the sum of the two endpoint errors plus the shift M/R=T of the baseline.
This simultaneously covers a continuum of frequencies, even with the
choice of frequency made after observing the points. No independence
between height blocks is used.

## What remains for actual zeros

The true-zero estimates currently established here bound the total
moving count by O(T log T) at h comparable to 1/log T. They do not
bound its weighted mean absolute deviation by O(T). The model's
four-index covariance is the missing arithmetic input; fixed-test PCC
does not assert (2). The constant can be replaced by a bounded-variation
background g(y) when its projection against w(y)sin(omega y) is O(T);
in particular every even integrable background has zero projection.

