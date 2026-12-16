# A sharp Mellin-energy test for a Vaughan Type II block

This is a paper argument for the actual arithmetic coefficients. It
does not assume RH, GRH or a pair correlation law. It is not a bound
for the whole centered triangle. It concerns logarithmic averaging of
the Mobius cutoff in the exact identity, NOT a bound uniform at each
hard cutoff. No averaging in the center K is involved.

## 1. The estimate and its range

Use the signed smooth shell B of DirectVaughan.md, with fixed interior
profiles, K^delta <= M <= K^(1-delta), L=log K. Use variables x,r,j in
T=m_U*Lambda_{>V}*1 as in DecoupledVaughan.md section 1. Choose
 U0=M^.14, U1=M^.19, V < M^.30/2
and average the EXACT identity, including the Type I piece, in
dU/(U log(U1/U0)) on [U0,U1]. Restrict the Lambda variable r of the
averaged Type II piece to an interval I inside [M^.30,M^.39]. Write

 lambda(d)=mu(d) (log_+(U1/d)-log_+(U0/d))/log(U1/U0),
 A(s)=sum_d lambda(d) d^(-s), P_I(s)=sum_{r in I} Lambda(r) r^(-s),
 T_I=(mu-lambda)*Lambda_I*1,    Lambda_I(r)=Lambda(r) 1_I(r).

The whole interval may be partitioned into J consecutive doubled
blocks, allowing the last block to be partial (1<=J<<L). Then for
any fixed compact positive interval of t/M,

 integral |zeta(1/2+it) A(1/2+it) P_I(1/2+it)|^2 dt << M J L.        (1)

For a fixed smooth nonnegative time cutoff of positive integral,
the corresponding lower bound is >> M J L if the interval consists
of J whole doubled blocks. This remains true with prime powers present.
In particular a single full doubled block has order M L; the entire
range [M^.30,M^.39] has order M L^2. This is a genuine lower bound
for the Mellin energy, not for a signed oscillatory integral.

On the support n comparable to K, T_I(n)=-(lambda*Lambda_I*1)(n):
indeed (mu*1)*Lambda_I=Lambda_I vanishes there. The smooth shell
satisfies the actual bounds

  integral_{M<=|m|<=2M} |S_{T_I}(m)|^2 dm/M << K J L,
  |B(T_I,T_{I'})| << K L sqrt(J J').                                  (2)

For example H=K^.10 gives M=K^.90; the scales U1 R extend to K^.522,
past the cutoff K^(.40-sigma) of AllShellMixed. The new estimate is
not a power saving on that larger range. Two single blocks cost at
most K log K, the desired per-shell order, whereas the entire interval
by this method costs K log^2 K. No assertion on the other blocks or
their cross terms is implied.

## 2. The mean-square theorem and its exact margin

Use S. Bettin, V. Chandee and M. Radziwill, The mean square of the
product of zeta(s) with Dirichlet polynomials, Theorem 3, page 4,
https://arxiv.org/pdf/1411.7764 . It applies to the product of the
two polynomials above with the longer length N=M^.39 and shorter
length D=M^.19, and coefficients O_epsilon(n^epsilon). The smooth
weight phi is fixed and nonnegative supported in [1,2]; fixed
subintervals of the comparable height range follow by rescaling and
a finite partition. For s=1/2+it the theorem gives

 (1/T) integral phi(t/T) |zeta(s) A(s) P_I(s)|^2 dt
   = c_phi [ (log T + c'_phi) Q(a) + R(a) ] + O(M^(-c)),                (3)
 a=lambda*Lambda_I,
 Q(a)=sum_{d,e} a_d a_e/[d,e],
 R(a)=sum_{d,e} a_d a_e/[d,e] log((d,e)^2/(de)),

with c_phi=int phi>0, c'_phi fixed, [d,e]=lcm and (d,e)=gcd.
This holds for T a fixed multiple of M and ALSO T=M^.99 with
THE SAME coefficients, chosen using M rather than T. Indeed the three
un-normalized errors up to M^epsilon are T^.5 N^.75 D, T^.5 N D^.5,
and N^1.75 D^1.5. The exponents at T=M are .9825, .985, .9675
and at T=M^.99 they are .9775, .980, .9675; all have strict margins.
In particular subtracting the two versions of (3) eliminates R(a)
and c'_phi exactly. The lower-height integral is nonnegative, so
for T comparable to M the left hand side of (3) is bounded below by
 c_phi (.01 log M + O(1)) Q(a) - O(M^(-c)).
No derivative of a variable-length polynomial is taken here.

## 3. The Mobius quadratic form

Put U=U1, and F_l=sum_{l|d}lambda(d)/d,
G_l=sum_{l|d}lambda(d)log d/d. We show
 |F_l| << 1/(phi_E(l) L),  |G_l| << 1/phi_E(l),                         (4)
where phi_E is Euler's totient. Both vanish for nonsquarefree l.
For X>=1, sum_{n<=X} mu(n)/n=O(1) by the floor identity
sum_{n<=X}mu(n) floor(X/n)=1. Also
sum_{n<=X} mu(n) log(X/n)/n=O(1), since convolution with the
harmonic sum H_floor(X/n) gives exactly 1, and the integrated
O(n/X) error and the Euler constant term are bounded. Integrating
in dX/X gives the analogous bound O(log(2X)) for the square of the
log. On restricting to (n,l)=1 these last two bounds acquire at most
the factor l/phi_E(l): convolve mu with the indicator of integers
supported on primes dividing l; its reciprocal sum is l/phi_E(l).
For l squarefree substitute d=ln in F_l, G_l, using mu(ln)=
mu(l)mu(n)1_{(n,l)=1}. For each endpoint U_i write
log d=log U_i-log(U_i/d) on its support. This proves (4), as
log(U1/U0) is comparable to L.

Using (d,e)=sum_{l|d,e}phi_E(l) gives
 Q(lambda)=sum_l phi_E(l) F_l^2 << 1/L.
Here sum_{l<=U}1/phi_E(l)<<log(2U) follows by expanding
l/phi_E(l)=sum_{v|l}mu(v)^2/phi_E(v) and convergence of
sum_v mu(v)^2/(v phi_E(v)). Conversely sum_l mu(l)F_l=lambda(1)=1,
so weighted Cauchy gives Q(lambda)>>1/L.
For R(lambda) use the Jordan identity
 (d,e)^s=sum_{l|d,e}J_s(l), J_s(l)=l^s product_{p|l}(1-p^(-s)).
Its derivative at 1 satisfies
 J'_1(l)=phi_E(l)(log l + sum_{p|l} log p/(p-1)) <= 2 phi_E(l) log l.
Consequently
 R(lambda)=2 sum_l (J'_1(l)F_l^2-phi_E(l)F_l G_l)=O(1)
by (4).

## 4. Prime factors and higher powers

First restrict I to primes with weights b_p=log p. Each prime exceeds
U, so the lcm, gcd and their logarithms separate:
 Q(lambda*b)=Q(lambda)Q(b),
 R(lambda*b)=R(lambda)Q(b)+Q(lambda)R(b).
Chebyshev on each doubled block gives
 Q(b) <= sum_p log^2 p/p + (sum_p log p/p)^2 << J L + J^2 << J L,
 |R(b)| << L Q(b).
For J whole blocks the diagonal and the prime number theorem give
Q(b)>>J L. Thus Q(lambda*b)<<J, |R(lambda*b)|<<J L, and the
corresponding lower bound Q(lambda*b)>>J holds for whole blocks.
Apply (3) and the lower-height comparison.

For c=lambda*(Lambda_I restricted to p^j,j>=2), the absolute value
of each coefficient is at most K^epsilon by the divisor bound.
Sum first over a d with c_d nonzero. For d,e<=M^.58,
 sum_e 1/[d,e] <= tau(d)(1+log M)/d
by the gcd divisor identity. Also
 sum_{d:c_d nonzero} 1/d <= (1+log U) sum_{p^j>=M^.30,j>=2}1/p^j
    << (1+log U) M^(-.15),
by summing the geometric tail separately for p<=M^.15 and p>M^.15.
Thus |Q(c)|+|R(c)| saves a fixed power, and (3) shows its weighted
L2 norm squared is O(M^(1-c0)), c0>0. The triangle inequality in L2
preserves both bounds for the full input. This proves (1).

## 5. Transfer to a smooth frequency shell

Mellin inversion of b(n/K)e(mn/K) for the convolution above gives
the single factor zeta(s) A(s) P_I(s). Shift to Re s=1/2; the pole
at 1 has rapidly decreasing transform on |m|~M and coefficients
of polynomial growth. The Mellin transform of b(x)e(mx) has
rapid decay away from c M<=|t|<=C M for suitable positive
constants by repeated integration by parts in log x; trivial
polynomial bounds make the neglected total rapidly small. On this
height interval set
 Z(t)=1_{cM<=|t|<=CM} zeta(1/2+it) A(1/2+it) P_I(1/2+it) K^(it).
Then up to the indicated error, the shell function is the ordinary
Fourier integral in x of
 -sqrt(K) b(x)x^(-1/2) (2 pi)^(-1) integral Z(t)x^(it) dt.
Ordinary Plancherel in m, extension of the truncated main term to
all m, and Plancherel in log x now give (2) after dividing by M,
using (1) on both signs by conjugation. The bilinear estimate is
Cauchy with the bounded smooth frequency weight. The L2 lower
bound of section 4 is not transferred by this one-sided argument.

## Scope

This is not a proof that cancellation is impossible in the actual
Type II product. It shows precisely that taking the complete Mellin
norm on an aggregate interval of r and using it on each side loses a
logarithm already on this subrange. A phase-sensitive estimate, or a
method retaining more localization in x, is needed beyond that step.
The argument does not import any theorem into Lean.
