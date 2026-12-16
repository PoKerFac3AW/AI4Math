# The far side of the actual asymmetric bridge: a power saving by a reciprocal Mobius multiplier

Paper theorem under ordinary RH. Use precisely SmoothAsymmetricCoprime.md:
K^delta<=M<=K^(1/5-delta), D=C M with C>=64 fixed, P'=K/(4D^2),
b smooth compactly supported in (0,1), h(m)=varphi(m/M)/M supported on
1<=|m|/M<=2. Write e0(v)=exp(2 pi i v), and
 U_d=theta(d/D) sum_p log p b(dp/K) e0(mdp/K),
 V_e=sum_p log p eta(p/P') b(ep/K) e0(mep/K).
All p are genuine primes. Let f be smooth, zero through 1 and equal to 1
from 2 on, with fixed seminorms. For any fixed nu>0 put E0=M K^nu.
Then for some c=c(delta,nu)>0
 |integral h(m)e0(-m) sum_{d,e>=2,(d,e)=1} U_d V_e f(e/E0) dm|
       << K^(1-c).                                                        (1)
Equivalently the longer dilation can be cut back from O(M^2) to
2 M K^nu in that bridge, with smooth transition. This is not a bound
on each fixed common-divisor term, nor for a hard cutoff at E0. The
region with both dilations at most M times a small power remains.
We give details including the orientation sign: the relevant Mobius
phase is reciprocal, not linear.

## 1. The exact arithmetic variables and prime powers

Expand coprimality as sum_{g|d,e} mu(g) and write d=gA,e=gB.
Here A,B are independent; g need not be the exact gcd.
Insert a smooth factor tau(B/M), equal to 1 through 8 and zero from
16. The change is O_J(K^(-J)) for every J. Indeed for fixed prime p
on the right let Y=K/(gp). In the removed sum over B, B/Y is in
the fixed support of b and B>8M, hence Y>8M. Apply Poisson to
 b(v)(1-tau(Yv/M)) f(gYv/E0)
at spacing 1/Y with modulation e0(mv). Scaled derivatives of the
amplitude are uniform since the transitions occur only for bounded
scale ratios on the fixed support away from 0. The zero harmonic has
|m|>=M and the others have distance >> |k|Y. Thus arbitrary decay
survives the polynomial outer sums. The restriction e>=2 was automatic.
Now g>=K^nu/16 and g<=2D, so for large K the restriction d>=2 is
automatic too. In particular g is large on both sides of the identity.

Replace each prime sum by the corresponding full Lambda sum with the
same weights. For fixed g the cutoff eta is simply the extra envelope
factor eta(4 D^2 v/(gB)) at v=gBn/K. All scaled derivatives on the
support remain uniform. In the shell norm of SmoothAsymmetricCoprime §A,
the sums of the errors over A or B cost respectively
  << L (K/g)^(1/4) (M/g)^(3/4),   << L (K/g)^(1/4) M^(3/4),
where L=log(2K). The full sizes, before or after replacement, are
  << L (K/g)^(1/2) (M/g)^(1/2),   << L (K/g)^(1/2) M^(1/2).
These follow by summing the individual bounds; constants may depend
on C. All arithmetic scales are at least c_C K/M^2. Cauchy on the
shell for each g and the sums of g^(-5/4),g^(-3/2) show a total
replacement error O(K^(3/4) M^(5/4) L^2), a power saving by delta.

## 2. Uniform reduction to the same-orientation Hankel kernel

Take m>0; conjugate the smooth profiles for the other side. For X=K/d
or K/e and an envelope u as above, use the smooth RH explicit formula
as in CrossDilation §4. Only ordinates 1/2-i gamma with
gamma in J=[c_b M,C_b M], counted with multiplicity, are needed;
the other terms and the pole cost arbitrary inverse powers. Pick the
fixed interval with extra margins, since b is compact away from zero.
The term for gamma is
 -sqrt X X^(-i gamma) integral u(x) x^(-1/2-i gamma) e0(mx) dx.
After multiplying two such terms and integrating in m against
h(m)e0(-m), write t=gamma+gamma'. Apart from the two factors
sqrt X X^(-i gamma), the result has the form
 exp(i[-gamma log gamma-gamma' log gamma'+t+t log(2 pi)])
     M^(-3/2) exp(i[t log(t/(2 pi))-t]) F,                                (2)
where F is uniformly smooth in gamma/M,gamma'/M and the scaled
amplitude parameters. Negligible errors of any prescribed order
would suffice; in fact the smooth bounded-symbol version is exact.

Here are uniformity details. Put m=M v. In the first integral set
x=gamma z/(2 pi M v). The large phase is
 gamma - gamma log(gamma/(2 pi M v)) + gamma(z-1-log z).
After extracting the first phase, the integral is M^(-1/2) times a
smooth symbol: the amplitude is compact in z in a fixed positive
interval with bounded derivatives. Differentiating in gamma/M after
extraction produces factors M(z-1-log z). Near z=1 change variable
to the signed square root of 2(z-1-log z); each such factor vanishes
quadratically there and costs no extra power by stationary phase.
Explicitly the integral of y^(2j) times a fixed smooth amplitude
against exp(i gamma y^2/2) is O_j(M^(-1/2-j)) by j integrations by
parts using y exp(i gamma y^2/2)=(i gamma)^(-1) times its derivative,
then the second derivative estimate. Away from the saddle integrate by
parts arbitrarily often. The product has remaining v phase
t log(2 pi M v)-2 pi M v; put v=t z/(2 pi M) and apply the identical
argument with opposite curvature to obtain (2). All scaled derivatives
of all resulting symbols are bounded, including across the endpoints
of the support. In particular one has not used a pointwise first-saddle
remainder times the absolute number of cofactor pairs.

Use smooth doubled blocks g~G,A~X,B~Y, where X,Y<<M, G>>K^nu,
G<<M, with constants allowed in all these comparisons. The cutoffs
theta(gA/D), f(gB/E0), tau(B/M), and eta(4D^2 x/(gB)) are uniformly
smooth in these block parameters on the active support. Expand their
product with F in (2), including the smooth partition, in a Fourier
series on a fixed enlarged box in
  g/G, A/X, B/Y, gamma/M, gamma'/M.
Extend with smooth cutoffs outside the active box, and restrict the
integer sums to slightly enlarged fixed blocks; all Fourier coefficients
decay faster than any fixed polynomial uniformly. In the extracted
Hankel factor insert a fixed smooth psi(t/M) compactly supported on the
positive line and one on the possible sums t/M. For each Fourier term,
up to diagonal phases of modulus one and a scalar K, the remaining
bilinear form is
  sum_{gamma,gamma' in J} a_gamma b_gamma' H_G(gamma+gamma'),
  H_G(t)=M^(-3/2) psi(t/M) exp(i[t log(t/(2 pi))-t])
       times sum_{g~G} mu(g) g^(-1+it) e0(k g/(C1 G)).                    (3)
Here k is the first Fourier index, C1 the fixed period, and
  |a_gamma|=|sum_{A~X} c_A A^(-1/2+i gamma)|,   |c_A|<=1,
with the analogous B expression for b_gamma'. The factor g^(it) is
positive in the exponent because X^(-i gamma) includes d^(i gamma).
A,B have not been bounded individually in absolute value.

## 3. The reciprocal Mobius estimate used in (3)

For any fixed C2>=1 and c2>0, uniformly for
 c2 G<=F0<=G^C2, any fixed doubled interval g~G and subinterval I,
   |sum_{g in I} mu(g) e0(+- F0 G/g)| << G^(1-kappa)                     (4)
for some kappa>0 depending on C2. Constant factors in the range
may be absorbed by increasing C2. Here is a proof.

First for Z>=G^.09, Z<<G, and G^.7<=F1<=G^(C2+1), an ordinary sum
on any subinterval of n~Z of e0(+-F1 Z/n) saves a fixed power of G
relative to Z. Put k=ceil(2 log F1/log Z) (at least 2 unless the
ratio of logs is <=1/2, excluded for large G). If F1<=Z^1.5 use the
second derivative test directly, giving O(sqrt F1 + Z/sqrt F1).
Otherwise use k fixed-order van der Corput differences up to
  H=floor(Z (Z/F1)^(1/k)).
Here k is bounded in terms of C2, and Z^.49<=H<=Z^.95. Iterating the
normalized inequality |S/Z|^2<<1/H+avg_{h<=H}|S_h|/Z with Jensen
gives |S/Z|^(2^k)<<_k 1/H+avg|S_{h_1,...,h_k}|/Z. The fraction of
tuples with some h_i<H Z^(-1/(4k)) is O_k(Z^(-1/(4k))). For the
others the absolute second derivative after the differences is
comparable, with constants depending on k, to F1 prod h_i/Z^(k+2),
between constant multiples of Z^(-5/4) and Z^(-1). This follows by
integrating the derivative of order k+2 over the shifts; kH=o(Z).
The second derivative test now gives a fixed power saving. All
intersection intervals are allowed, including empty ones.

For Mobius let a=mu restricted to n<=G^.1, b=mu-a.
The convolution identity mu=2a-a*a*1+b*b*1 follows from mu*1 being
the convolution unit. The first term vanishes. In a*a*1 the inner
unweighted variable has size >>G^.8 and phase parameter comparable
to F0. The preceding bound summed over the other variables costs only
two extra logarithms. In b*(b*1) both variables exceed G^.1 and their
coefficients are bounded by the divisor function. Use dyadic lengths
Z,Y with ZY comparable to G. Apply Cauchy in n~Z and expand the other
variable y~Y against y'~Y. The fraction |y-y'|<Y G^(-.05) costs
O(G^(-.05)+1/Y) before square root, up to G^o(1). Otherwise the
remaining n sum has phase with parameter
  F1=F0 G |1/y-1/y'|/Z,
which lies between G^.7 and G^(C2+1), for large G. Its allowed n are
an interval since both products must lie in I. The preceding bound
therefore saves a fixed power. Divisor losses G^o(1), the square root
and logarithmically many blocks leave a positive kappa. This proves
(4) with no hypothesis on additive Mobius randomness.

## 4. Operator bound and assembly

With angular transform Hhat(xi)=integral H(t) exp(-i xi t) dt, we have
  |Hhat_G(xi)| << (1+|k|) M^(-1) G^(-kappa')
                       (1+|xi-log(MG)|)^(-2)                             (5)
for a fixed kappa'>0. Outside a sufficiently large fixed neighborhood
of log(MG), scale t=Mv and integrate by parts repeatedly. The derivative
of the phase divided by M is log(Mv g/(2 pi))-xi, separated uniformly
on the support, yielding arbitrary powers of M^(-1) and the indicated
decay. Inside the neighborhood the saddle is t0=2 pi exp(xi)/g.
The transform for each g before its coefficient is
  M^(-1) Phi(t0/M) e0(-exp(xi)/g) + O(M^(-2)),
with a fixed smooth compact profile Phi (including the constant
phase). This is uniform by ordinary stationary phase with smooth
amplitude and positive curvature, including where the saddle exits
the support. Now F0=exp(xi)/G is comparable to M, which is at least
a constant times G, and is at most G^C2 for some fixed C2 by
G>>K^nu. Apply (4) and partial summation to
g^(-1) Phi(t0/M) e0(k g/(C1 G)), with supremum plus variation
O((1+|k|)/G). This proves (5) after decreasing kappa' if needed.
The reciprocal 1/g in the phase cannot here be replaced by g.

Let l=log(2K). By the unit zero count including multiplicity,
  integral_I |sum_{gamma in J} v_gamma exp(i gamma xi)|^2 dxi
      << l sum |v_gamma|^2
for each unit interval I, by the smooth majorant and row sum of
(1+|gamma-gamma'|)^(-2). Apply this twice after Fourier inversion and
Cauchy on each unit interval, and sum (5) over them. This gives the
bilinear norm bound O((1+|k|) l M^(-1) G^(-kappa')).
Moreover
   sum_{gamma in J} |a_gamma|^2 << M l^2,                                  (6)
and likewise on the B side. To see this remove the harmless phase
X^(i gamma) in the A sum. Sobolev on each unit interval bounds the
squared supremum by a constant times the integral of the squares of
the polynomial and its derivative, whose coefficients only gain the
bounded factor log(A/X). Each zero bin has O(l) entries. Expanding
the integral on an interval of length O(M) costs O(M+X log(2X)):
the squared coefficient norm is O(1) and the integral off the diagonal
is O(X/|A-A'|), summed by rows. Since X<<M this proves (6). This step
is where the potential square-root cofactor loss disappears.

Combining (3),(5),(6) gives O(K (1+|k|) l^3 G^(-kappa')) per Fourier
term before its rapidly decaying scalar. Sum these scalars and the
O(l^3) dyadic triples. Since G>>K^nu this is a power saving; together
with §1 it proves (1). The argument works by signed summation in g
BEFORE taking the operator norm, not by declaring a fixed g harmless.

