# Selecting an actual hard Vaughan endpoint by the signed peak phase

New fixed-center paper result, ordinary RH. This is a bound for the
COMBINED correction to a real signed smooth square, not for the tail
square itself, not a small-energy assertion, and not a fixed endpoint
prescribed beforehand. It uses the large endpoint peak rather than
estimating its full energy away.

Let H=K^h, M=K/H with h in a fixed compact subinterval of (2/3,1).
Fix a positive a with 10a<min(1-h,3h-2) uniformly. Put
 U=U1=K^a, U0=K^(a/4), J=(log U)/2, V=H/sqrt(U),
 V'=V exp(tau), -1<=tau<=0, L=log K.
Use lambda from VaughanWholeFirst at U0,U1 and the original hard
v=Lambda 1_{r<=V'}. Let b be a fixed real smooth interior mask with
 D_b=integral b(x)b(1-x)/(x(1-x)) dx nonzero,
and let phi be smooth supported in 1<=|v|<=2, not identically zero,
phi(-v)=conjugate(phi(v)). Use the same b in both slots of B.
In particular this includes imaginary odd multipliers with the stated
nonvanishing condition. For some tau, at the given K,
             |B(f,f)-B(T_hard,T_hard)| << K^(1-c)                       (1)
for a fixed c>0. Here T_hard=(mu-lambda)*(Lambda-v)*1, f=Lambda-1.
In particular U V' is between H K^(a/2)/e and H K^(a/2).
The assertion is existence for this profile, shell and center. Distinct
shells may choose distinct parameters. We do NOT discard the two
mixed terms individually, nor claim that T_hard is simpler in norm.
The analytic arguments have not been verified in Lean.

## 1. Uniform size of the centered remainder

Use I_c with v_c=(Lambda-1)1_{r<=V'}+w(r/V') as in VaughanCenteredHard.
For the normalized shell norm ||.||=sqrt(E(.)) one has uniformly
                           ||I_c|| << sqrt K L^2.                      (2)
We give the details to cover the longer J and the sharp jump. In
VaughanSupercriticalMixed the proof of its individual estimate (1)
uses J only in the dyadic length count, the lower bound on y/M and
the rational box length. Here 1+J=O(L), y/M >> U exp(-J)=sqrt U
for its long-cofactor terms, U exp(J)=U^(3/2)<<M^(1/2),
U<=sqrt H and U/M saves a fixed power. Thus the smooth part has norm
O(sqrt K L), uniformly in tau.

In the edge piece with rho(log(r/V)-tau), replace the unit background
by the continuum integral, at pointwise cost O(K^epsilon K/V) by
VaughanCenteredHard. This is power-saving compared with sqrt K since
V=K^(h-a/2). For the difference between Lambda and that continuum,
the fixed-u twisted transform from VaughanShiftedHard sections 2-3
with the pole removed has norm O(sqrt K L) for |u|<=K^100. Indeed
the shifted-ordinate argument is pointwise in u and uses exactly
the margins just checked. The finitely many trivial residues are
negligible even pointwise: after the real shift sigma<=-2 each is
bounded in absolute value by O(K^epsilon (K/V) V^(-2)), by summing
over y comparable to K/V before stationary phase. The contour remainder
can be made arbitrarily small by choosing its fixed shift.

To recover a UNIFORM sharp endpoint, take a smooth compact Fourier
truncation at T=K^100, equal to one near 0. The L1 cost of the
truncated transform of rho is O(log T) by bounded variation. In
physical log coordinates this convolves rho with a scaled Schwartz
kernel of integral one. Away from its unique jump the error is
O(1/T+(1+T |log(r/V')|)^(-2)) by the piecewise Lipschitz bound.
For r comparable to V, the discrete sum of these errors costs O(1+V/T)
and the integral costs O(V/T). The nearest integer is paid in full,
including at exact equality. With Lambda weights and summation over
y this costs O(K^epsilon K/V), which proves (2).
This uses no uniform sharp-cutoff conclusion from an averaged norm alone.

## 2. A separated jump representation

Set Z=K/V'=M sqrt(U) exp(-tau), and denote the shell transform of a
sequence by S. From the exact decomposition on the interior,
  S(T_hard)=S(f)-S(I_c)+P_tau+R_tau,
  P_tau(m)= K/(2 pi i m) sum_{l<=U} F_l
           sum_{(k,l)=1} Bhat(Zk/l-m),   B(x)=b(x)/x,
  F_l=sum_{l|d} lambda(d)/d.
This is the jump calculation of VaughanHardPeak sections 1-2; the plus
sign occurs because T=f-I. Uniformly
 ||R_tau|| << K^epsilon(K/V+K/M^2),
 ||P_tau|| << K^(1+epsilon)/(M^(3/2) U^(1/4))=:P0.
For the second bound use spacing Z/U^2>=M/U^(3/2) and
sum l |F_l|^2<<1/L. The error and this upper bound use no small-J
restriction. We may keep only nonzero reduced fractions x=k/l with
c1/sqrt(U)<=|x|<=C1/sqrt(U) for fixed sufficiently wide constants
independent of tau. Omitted centers are negligible by Schwartz decay.
All retained centers are polynomially many and mutually separated
by a fixed power of K; their distance from zero is comparable to M.

Write A0=K^2/(M^3 U^2 L^2). The total error in replacing
 B(T_hard,T_hard)-B(f,f) by B(P_tau,P_tau)
is o(A0), with a fixed power margin, uniformly in tau. Indeed on
division by A0 the largest cross errors from (2) and R_tau are
bounded, up to K^(O(epsilon)), by
   (M^3 U^(7/2)/K)^(1/2),   M^(5/2) U^(9/4)/K,   U^(7/4)/sqrt M
respectively, and each tends to zero by the initial margins.
Their squares and B(f,f) are also negligible (P0^2>=A0).
This comparison uses ||f||<<sqrt K L under RH.

## 3. The signed phase is detectable with positive tests

Distinct centers do not overlap up to an arbitrarily small power error.
On the diagonal set m=Zx+v, extend the v integral using Schwartz decay
and replace phi(m/M)/(m/M)^2 by its value at Zx/M. With
 g(y)=phi(y)/y^2 extended smoothly by zero and e(u)=exp(2 pi i u),
 B(P_tau,P_tau)= -D_b K^2/(4 pi^2 M^3)
          sum_{x=k/l} F_l^2 g(Zx/M) e(-Zx) + o(A0).                     (3)
Indeed integral e(-v) Bhat(-v)^2 dv=D_b by Fourier inversion.
The smooth replacement costs O(P0^2/M)=o(A0), directly by summing
the squared coefficients with the first moment of |Bhat|^2.
Both signs of x occur, so (3) is real.

Fix an interior v0>0 with g(v0) nonzero, and tau0=-1/2.
Choose a prime l0 in [.6U,.8U] by the prime number theorem and the
nearest integer k0 to v0 exp(tau0) l0/sqrt U. This is positive and
less than l0 for large K, so x0=k0/l0 is reduced. Since 2 l0>U,
 |F_{l0}|=log(U/l0)/(l0 log(U/U0)) >> 1/(U L).
Take a nonnegative smooth test chi of integral one supported in a
sufficiently small fixed neighborhood of tau0 inside (-1,0).
Then |integral chi(tau) g(Zx0/M) dtau| is bounded below by a fixed
positive constant, by continuity and the rounding error O(1/sqrt U).

Integrate (3) against the TWO nonnegative tests
 chi(tau) [1 +/- Re(omega e(Z x0))]
with a unit omega chosen to project that last nonzero integral onto
its real magnitude. The unmodulated integrals are negligible by
repeated integration by parts. In the modulated ones only x=x0 and
x=-x0 have a zero frequency in one term. For every other combination
|Z(x +/- x0)|>=M/U^(3/2); all derivatives of the remaining amplitudes
are uniformly bounded on the retained centers. Thus the two integrals
have opposite signs and magnitudes >> A0, even after restoring the
uniform errors of section 2. In particular the real scalar
 B(T_hard,T_hard)-B(f,f) attains both signs in [-1,0].

## 4. Crossing the discrete thresholds

This scalar is a step function of V'. At one crossing r=V' the
change to the transform of T_hard has norm
 << K^epsilon K/V
since it is supported on multiples of that one integer, with coefficient
bounded by the divisor bound times log K. The total scalar jump is
therefore at most
 O(K^epsilon K/V (P0+sqrt K L^2+K^epsilon K/V+K^(1+epsilon)/M^2)).
This is O(K^(1-c)): the leading term divided by K is at most
K^(2 epsilon) U^(1/4)/sqrt M, and the remaining terms have fixed
power margins as well. A zero plateau gives (1) directly. Otherwise
pass between the two opposite signs found in section 3; adjacent
plateaux at a sign change differ by at most this bound. This proves
(1) with an actual integer hard cutoff, since v depends only on floor V'.

The potentially very large artificial jump survives inside T_hard.
Selecting the sign crossing is not an algorithm for bounding that
remaining square. In particular (1) does not prove the frozen target.
