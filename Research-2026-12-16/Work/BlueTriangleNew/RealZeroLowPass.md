# Real-zero low-pass theorem for half-period imbalance

Paper proof under ordinary RH. This controls genuinely arithmetic low
frequencies, not the remaining high frequencies. It uses neither PCC
nor GUE. The finite unsmoothed reduction is in BlueRHHalfPeriod and
BlueRHDyadicHalf; its stochastic comparison is in HalfPeriodLaw.md.

## 1. Result

Let L=log T, T large, and mu be the ordered difference multiset of the
zeta ordinates in (T,2T], counting multiplicities and all self-pairs.
Use the transform fhat(s)=int f(y)exp(-isy)dy. Fix a real even Schwartz
kernel psi with smooth Fourier transform supported in [-1,1], psiHat(0)=1,
and write psi_delta(y)=psi(y/delta)/delta. For
 0<h<=pi/L,  1/L<=delta<=1,   C_h(y)=mu([y-h,y)),
put A=C_h * psi_delta. With B=T L^2/(4 pi^2), uniformly

 int_{-1}^1 |A(y)-B h| dy << T h (L+1/delta),                         (1)
 int_{-1}^1 |A(y)-A(-y)| dy << T h^2 (L+1/delta^2).                  (2)

In particular (2) costs O(T/L) if delta >= 1/sqrt(L), so also when
delta >> 1/loglog T. Even delta=1/L costs only O(T). Constants depend
only on the chosen kernel. Sharp Riemann-Stieltjes endpoint conventions
change none of the displayed Lebesgue integrals.

## 2. Precise spectral input

Write W(d)=4/(4+d^2) and F(s)=Fourier[W mu](s). On |s|<=L one has

 F(s) = T/(2 pi) (L^2 exp(-2|s|)+|s|) + R(s),
 |R(s)| << T [1 + L exp(-|s|) sqrt(1+|s|)] + L exp(|s|).             (3)

Here is a derivation with the needed additive error, rather than
extrapolating the fixed-support limiting theorem. Use Montgomery,
'The pair correlation of zeros of the zeta function',
https://public.websites.umich.edu/hlm/paircor1.pdf, (18),(23)-(31)
at sigma=3/2. For height U=T or 2T and 1<=x=exp(|s|)<=T, (23)-(26)
replace the integrated square on [0,U] by 2 pi times the full weighted
pair sum on (0,U], with O(log^3 U) error. The first component has squared
norm U log^2(U)/x^2+O(U log(U)/x^2) by (27). The prime Dirichlet
component has squared norm U(log x+O(1))+O(x log(2x)) by (28),(29);
for bounded x this also follows immediately by convergence of the
squared weighted coefficients. The two remaining components have
squared norms O(U/x^2) and O(x) by (30),(31). Since x<=U, their sum
has norm O(sqrt U/x+sqrt x). Cauchy on cross terms of the log main
component with the prime polynomial or the errors costs at most
O(U L sqrt(1+|s|)/x). Cross terms of the prime polynomial with the
errors cost O(U + sqrt(U x (1+|s|)))=O(U+x L), using 2ab<=a^2+b^2.
The constants here are uniform through x=T; the L x error must be kept.

Subtract the formulas at 2T and T. The mixed pairs across the boundary
T cost O(L^3): divide each side into unit intervals with O(L) ordinates
and sum O(L^2)/(1+(m+n)^2) over distances m,n<=T+1. The change of
log(2T) to L costs O(T L exp(-2|s|)). This proves (3) including at zero.
Since Fourier[W]=2 pi exp(-2|s|), defining nu=W(mu-B dy) removes the
first term of (3) exactly, not approximately:

 nuHat(s)=T|s|/(2 pi)+R(s),  |s|<=L.                                 (4)

## 3. Removing W without losing the frequency cutoff

Put D=(mu-B dy)*psi_delta. We claim for k=0,1

 int_{-2}^2 |D^(k)(y)| dy << T (L+delta^(-1-k)).                      (5)

Write r=y-d. Since 1/W(d)=1+(y-r)^2/4, D^(k) is a combination with
bounded polynomial coefficients in y on this interval of convolutions
nu * [r^m psi_delta^(k)(r)] for m=0,1,2. Their multipliers are
delta^(m-k) b_{m,k}(delta s) where b is smooth, compactly supported in
[-1,1], namely i^m times the m-th derivative of (iu)^k psiHat(u).
Thus no frequencies beyond 1/delta<=L are used, even after unweighting.

For the ramp T|s|/(2 pi), scaling gives whole-line L1 norm
O(T delta^(m-k-1)). Indeed the inverse transform of |u| b(u) is
integrable: it is bounded, and O((1+|y|)^(-2)) away from zero by
two integrations by parts on the two half intervals, allowing the
derivative jump at zero. For R it suffices to use the L-infinity
bound from integrating its absolute transform on |s|<=1/delta.
The constant term costs O(T delta^(m-k-1)). For the exponentially
decaying term use |delta^(m-k) b(delta s)| << 1+|s| uniformly:
only m=0,k=1 has a negative exponent, and then b(u)=iu psiHat(u).
Thus this term costs O(T L). The last error costs
O(delta^(m-k) L exp(1/delta)). If 1/delta>=L/2, this is
O(T delta^(m-k-1)); otherwise exp(1/delta)<=sqrt T and it costs O(T)
for sufficiently large T. These bounds prove (5).

## 4. Moving averages and limits

D is even. Since A(y)-Bh=int_0^h D(y-u)du, (1) follows from (5) at
k=0, using h<=1. Moreover A(y)-A(-y) equals
int_0^h (D(y-u)-D(y+u))du. Integrating the absolute derivative over the
connecting intervals and applying Tonelli costs <=h^2 int_{-2}^2 |D'|,
giving (2). In the half-period reduction the odd test (1-|y|)_+
sin(omega y) sees only half this difference.

For omega=J log 2 >= L and h=pi/omega, (1) already puts the low-pass
part of each E_t inside the O(T) budget. It is important that the
remaining statistic C_h-A has NOT been bounded by O(T). When psiHat
is identically one on [-1+epsilon,1-epsilon] and delta=1/L, this
remainder retains frequencies beyond (1-epsilon)L, including the
target omega. Thus (3) has not been continued into the conjectural
Montgomery range. This is a rigorous partial bound, not the complete
sharp Goldbach estimate.

