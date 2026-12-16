# A quantitative four-sevenths estimate: the moving small-mass cutoff

Paper argument, ordinary RH only as in SharpMirrorSmallMass (SMS).
Use L=log(2X), l=log L, E=exp(O(L/l)) with an ABSOLUTE implied
constant; the latter may change a fixed number of times. All lengths
are between constants and fixed powers of X. Our claim is SMS with
delta=C0/l, C0 a sufficiently large fixed constant, and an O(X L)
bound with constant independent of X. This applies to the entire
positive vector (all squarefree d) before the final Cauchy step.
In combination with BlueHarperJoin it gives the whole sharp
coprime packet in one doubled denominator interval on both sides,
not the union of all denominator scales.

References and conventions. We use the q=1 normalization, exact
Kuznetsov identities, cusp formulas and Bessel transforms of
S. Drappeau, https://arxiv.org/pdf/1504.05549 sections 4.1-4.3.
The exceptional-level argument below is a quantitative variant
of his (4.29)-(4.30), not substitution of a moving epsilon into
his estimate. We use the classical bound nu<=1/4 on exceptional
spectral parameters t=i nu. No bound with an unspecified epsilon
is used in the critical range. For integers n<=X^O(1), tau(n)<=E:
primes <=sqrt(L) cost at most (1+O(L))^sqrt(L) and the others
have O(L/l) prime factors with multiplicity. This includes every
fixed power of a divisor bound used below.

## 1. A local spectral bound with room in the level

At level r, either cusp infinity or 0 (Fricke normalization),
write a_f(n) for the Fourier coefficient in front of
sqrt(y) K_{it}(2 pi |n| y) e(nx), absorbing fixed normalization
constants. This corresponds to sqrt(|n|) rho_f(n) up to fixed
factors in the cited normalization. Both signs of n are allowed.
The following bounds use an interval |n|~P with P<=r and one
sign; the same bounds hold with P<=C r for any fixed C. For
regular Maass spectrum up to |t|<=B, B>=1, including Eisenstein
integration, we have
 sum_f |sum c_n a_f(n)|^2 / cosh(pi t_f)
        << (1+B)^O(1) sum |c_n|^2.                              (1)
For exceptional spectrum alone, we have
 sum_f (r/P)^(2 nu_f) |sum c_n a_f(n)|^2 << L^O(1) sum |c_n|^2.  (2)
In particular these bounds do not require the level-uniform
constants implicit in an epsilon large sieve.

Here are details. At infinity the strip 0<=x<1, y>1/r embeds
modulo translations: an element with nonzero lower left entry
has that entry of size at least r, so the image has height
<=1/(r^2 y). At zero use Fricke. Take a fixed nonnegative smooth
bump h, positive on an interval in (2,3) and supported there.
For (1), use the strip with z=P y, test against
 sqrt(y) h(z) sum c_n e(nx) F_t(2 pi |n| y)/I_t(|n|/P),
 F_t(u)=sqrt(cosh(pi t)) K_it(u),
 I_t(v)=int h(z) F_t(2 pi v z)^2 dz/z.
Pairing at parameter t=t_f recovers the conjugated coefficient
sum divided by sqrt(cosh(pi t_f)), with the test coefficients
conjugated if needed. The test and its first t derivative have
squared L2 norms <<(1+|t|)^O(1) sum |c_n|^2 by x orthogonality.
Indeed on compact positive u ranges F_t and its first derivative
are polynomially bounded, and I_t(v)>>1/(1+|t|) uniformly.
For large t these facts follow directly by inserting
 I_{+-it}(u)=(u/2)^(+-it)/Gamma(1+-it) (1+O(1/t))
in the connection formula for K (the series after the leading
term and its differentiated series are O(1/t)). The leading
real sinusoid has amplitude comparable to t^(-1/2) by Stirling;
its square averages to half-amplitude squared up to O(1/t)
relative error by integration in log z. Compact t follows by
continuity and non-identical vanishing. Apply the one-dimensional
Sobolev inequality in t on unit intervals before Bessel/Plancherel
for the strip tests extended by zero. This proves (1); for the
continuous spectrum the pairings are ordinary integrals of
compactly supported tests.

For (2) take z=r y instead and F_nu(u)=(P/r)^nu K_nu(u),
with u=2 pi |n| z/r. If P/r is bounded below use the same
argument on 0<=nu<=1/4. For P/r small, to avoid even a logarithm
loss one may instead allow a fixed power of L in (2) throughout:
I_nu is bounded below by an absolute constant by
 K_nu(u)=int_0^infty exp(-u cosh v)cosh(nu v) dv
on v in [log(1/u),log(1/u)+1]. The normalized F_nu and its
derivative are O((1+log(r/P))^2) by the same integral, splitting
there. This proves (2) with the permitted L^O(1) loss, which
is all we assert when P/r is small.

The holomorphic part in the regular Kuznetsov bound also costs
at most a polynomial in the weight k. Use the following strip argument for all k>=2. In the
Petersson normalization the expansion of y^(k/2) f has basis
waves e(nx) y^(1/2) F_k(ny), where
 F_k(u)=(4 pi u)^((k-1)/2) exp(-2 pi u)/sqrt(Gamma(k-1)).
Their squared integral du/u on u>=n/r is bounded below uniformly
for n/r bounded (the gamma tail at a fixed point). The strip
test with those waves divided by this integral has norm squared
O(sum|c_n|^2), giving the Petersson-normalized bound by Bessel.
One may truncate at finite height first. Fixed polynomial factors
in k due to alternative normalizations are harmless.

## 2. Quantitative switching with a short terminal proof

Write S(Q,Y) for the supremum over subintervals J of [M,2M]
of
 sum_{r~Q} sum_{exceptional f at infinity}
        Y^(2nu_f) |sum_{m in J} a_f(m)|^2.
Take Q>=M>=1. We claim
                 S(Q,Q^2/M) << E Q M.                           (3)
For Y>=1 we can use a nonnegative fixed smooth Kuznetsov test
phi(Yx) supported on x~c/Y with c>0 a sufficiently small absolute
constant. Its exceptional transform, with the usual cosh factor
included in the spectral measure, is positive and >=c1 Y^(2nu)
for all 0<nu<=1/4. Indeed the difference J_{-2nu}-J_{2nu}
divided by sin(pi nu) has that lower bound from the first terms
at small x, by the power series (use the order derivative when
nu log(2/x)<=1). Its absolute value is
O(log(2Y) Y^(2nu)), also after any fixed number of scaled test
derivatives. For regular parameters the transforms are
O_A(log(2Y)(1+|t|)^(-A)) for each fixed A, and likewise for
holomorphic weights. These are the small-argument bounds directly
from the J series and integration by parts in log x. The same
absolute bounds hold for the opposite-sign transform from K.
Test factors x^(it') cost at most (1+|t'|)^O_A(1) in these
bounds. Thus (1) handles regular terms at cost L^O(1) Q M.

Majorize r~Q by a fixed smooth nonnegative g(r/Q) with slightly
enlarged support. In the geometric side at infinity the moduli
are r j with j~M Y/Q. Interchange r and j as in Drappeau (4.29),
using that S(m,n;r j) at infinity depends on the product only.
At each new level j the test is
 phi(Yx) g(4 pi sqrt(m n)/(j Q x)).
Insert a redundant smooth restriction j~M Y/Q. Mellin inversion
of g separates m,n with phases m^(it'/2), n^(it'/2). For each
spectral sum, partial summation in the two intervals costs at
most (1+|t'|)^2 times the SUPREMUM OF THE SUM OF SQUARES over
subintervals: first represent each twisted vector as an integral
of interval vectors, then use Minkowski and Cauchy. The remaining
integral converges absolutely by the test bounds and rapid Mellin
decay. Thus when M Y/Q is above a suitably large multiple of M,
  S(Q,Y) << L^O(1) [(Q+M Y/Q)M + sum_{Q'~M Y/Q} S(Q',Y)],       (4)
with only O(1) doubled intervals Q'. The scale constants depend
only on the fixed tests. This step uses no divisor estimate.
Any convention with a diagonal test term has it bounded by the
same regular cost.

Set A0=exp(sqrt(L)). If Q>C1 A0 M for a sufficiently large
absolute C1, decrease Q^2/M to Y=Q^2/(M A0), costing A0^.5
by 2nu<=.5. Apply (4); the levels Q' are comparable to Q/A0
and >=M. Decrease Y again to Q'^2/M at cost O(A0^.5). Dividing
by Q M gives, for F(Q)=S(Q,Q^2/M)/(Q M),
 F(Q) <= C L^C [A0^.5 + max_{Q'~Q/A0} F(Q')].                   (5)
This costs exp(O(sqrt(L) log L)) in O(sqrt(L)) steps, not one
divisor bound per step.

Base M<=Q<=C1 A0 M: use the first Kuznetsov expansion directly
with Y=Q^2/M. The moduli k=r j are comparable to Q^2, each
with at most tau(k) factorizations. Separating the smooth test
in m,n on doubled intervals by Fourier inversion and partial
summation, it suffices to bound the absolute Kloosterman
bilinear sum for two integer subintervals. Opening the inverse
classes gives
 sum_{a b=1 mod k} min(2M,k/|a|) min(2M,k/|b|) << E(k+M^2),
where a,b are nonzero least absolute representatives (k=1
trivial). Indeed on doubled absolute sizes A,B the count is
at most E(1+AB/k) by factoring 1+h k, |h|<=O(AB/k), excluding
zero. Sum the doubled boxes. Including the 1/k geometric factor
gives E(Q^2+M^2) <= E Q M since A0 is absorbed. This proves (3).
It also holds for smooth m weights of bounded variation independent
of r by partial summation. We do not require arbitrary m weights.

## 3. The only near-critical off-diagonal

Use C=B, D=W0, R=V^2 below, with fixed comparability factors.
These letters refer to lengths, not the large constant C0 or
the determinant variable in SMS. We first prove for the ranges
 log_T C in [.56,.58], log_T R in [.54,.58],
 log_T D in [.27,.31], N<=T^.45,
the following inequality for arbitrary b_{n,r}, r~R, |n|~N,
n nonzero, with fixed smooth majorant-type weights G,H:
 |sum_{c,d,r,n; (c,rd)=1} G(c/C)H(d/D)b_{n,r} e_c(n inv(rd))|
       << E sqrt(C D R max(C,R)) ||b||_2 .                     (6)
Poisson summation in d gives the factor D/c and
 sum_m Hhat(mD/c) S(n inv(r),m;c).
At m=0 the Ramanujan bound and sum_{c~C}(n,c)<<C tau(|n|)
give E D sqrt(R N)||b||_2, admissible. For m nonzero dyadize
|m|~M; beyond T^.02 C/D discard by Schwartz decay, using fixed
orders. Thus M<=T^.34, and both M,N are <R by a fixed power.
At level r the displayed Kloosterman sum is the cusp pair
infinity,0 at modulus c sqrt(r), with m at infinity (choose
the Fricke scaling; see Drappeau (4.33) at s=q=1). The factor
in front of the Kuznetsov geometric sum is therefore O(D sqrt(R)).

For precision the test variable is x=4 pi sqrt(|mn|)/(c sqrt(r)),
x~1/Z, Z=C sqrt(R)/sqrt(MN)>>1. Replace c by this expression
solved for c, insert fixed smooth extensions on m/M,n/N,r/R,
and Fourier separate in these three coordinates. As in Drappeau
Prop. 4.13 this costs only a constant times
(1+M D/C)^(-10): each fixed order of x d/dx and of the normalized
auxiliary derivatives has that bound; frequency tails are taken
to any fixed order. In particular after partial summation the
m sequence used in (3) is an interval with no level dependence,
and arbitrary residual n,r phases enter b without norm loss.
Signs are split separately.

Regular Cauchy by (1) costs sqrt(R M)||b||_2 up to log powers
inside the geometric normalization, by rapid spectral decay.
For exceptional Cauchy apply (2) on the n side and (3) on the
m side. The available product of square-root weights is
 (R^3/(N M))^nu; the transform needs Z^(2nu) up to log factors.
The ratio is bounded by max(1,C/R)^(.5), by Selberg. Consequently
the total including D sqrt(R), summed in M, is bounded by
 E D R sqrt(C/D) max(1,C/R)^(.5) ||b||_2,
as asserted. All losses of type E in (6) occur only a fixed
number of times.

## 4. Application to the actual four-variable sum

In SMS (5) take delta=C0/l, eta=delta/200 for sufficiently
large X. Use the truncation and weight-separation exponent
epsilon=c0 eta with sufficiently small ABSOLUTE c0. Polynomial
decay orders in truncating the original tails are discussed
below. We have A~V D, B=C,
 U << X^(2epsilon) A B/T, U<<V, V<=O(T^(2/7-eta)),
 A<<T^(4/7-f), V>>T^(1/7+eta-f), B<<T^(4/7).
After separating and grouping lD_det into u the sum, up to
the factor E X^O(epsilon), is
 sum_{c~C,d~D} a_c a'_d sum_{u,v;(c,vd)=1} b_{u,v} e_c(u inv(vd)),
where |a|,|a'|,|b|<=1, 1<=|u|<=U, v~V. Apply Cauchy on c,d,
majorizing the second factor's square by fixed nonnegative smooth
weights G,H. The first squared factor is O(CD). In the second
factor the diagonal uv'=u'v has O(U V log X) pairs by reducing
u/v, contributing O(C D U V log X). For the other terms group
 n=uv'-u'v, r=vv'; then 0<|n|<<UV, r~V^2.
The resulting b_{n,r} has norm <=E U V. Indeed each r gives
<=E pairs v,v'; for fixed v,v' each n has at most
1+O(U gcd(v,v')/V) representations. Summing squared counts first
by n uses at most O(U^2) total multiplicity times that maximum,
then sum gcd(v,v')<<V^2 log X. This argument needs U<<V.

Put K^2=C R(C+R D)+C^2 D R+D^2(U V)R.
The non-diagonal geometric sum is << E K U V when (6) applies,
as its K^2 contains C D R max(C,R). Outside that range we
only need <<_a X^a E K U V for a small FIXED a>0 by Drappeau
Theorem 2.1 (q=s=1, N<<UV<=O(R), split both signs).
One can equivalently double the s interval to include the
singleton 1. The power is applied only after the exact diagonal
was removed. This is important near the lower endpoint of V.

Dividing the original four-variable sum by A B, this gives up
to E X^O(epsilon) the diagonal (CD/T)^.5 and the non-diagonal
(K^2/T^2)^.25, the latter with X^a only outside (6). Here
 CD<<T^(1-eta), C^2 R << T^(12/7),
 C D R^2 ~ B A V^3 << T^(2-3eta),
 C^2 D R ~ B^2 A V << T^(2-eta),
 D^2 U V R << X^(2epsilon) T^(11/7).
If any of log_T A, log_T B is below .57 or log_T V below .284,
the two terms near exponent 2 instead have fixed positive gaps
(at least .001 for sufficiently large X), so use fixed a there.
Otherwise log_T D lies in [.27,.31], R and C satisfy (6), and
UV<=T^.45 for sufficiently large X. This verifies all uses of
(6) and all fixed-epsilon margins.

## 5. Uniformity of SMS outside the critical estimate

One must not read every earlier X^o(1) as E. Here is the split.

* The two axes and interpolation errors have the same absolute
bounds as SMS section 1. In the complement all large primes
exceed T^.13 independent of delta, and their product exceeds
T^(4/7-.05). The RH Mertens estimates with unspecified epsilon
occur only with fixed power slack on the full physical diagonal.
No RH Mertens savings occur in (6).
* For the positive shell majorant choose a fixed compact Gevrey-2
bump away from zero. In VaughanMirrorSquare section 1 take the
spline degree J0=ceil(300/epsilon)=O(l), <<L. The interpolation
error is O((1+J0)L^2/X) by positivity and support; endpoints
are a distance >>J0 from zero and 3X. Up to order J0 the
differences of the square of the taper are bounded by
(C L^3/X)^j times a fixed constant by distributing differences
among distinct boxes and using the binomial product rule. The
scaled spline derivatives therefore cost at most (C L^3)^j by
partition of unity of the lower splines; final convolution with
a probability bump preserves these bounds. Fourier truncation
of each of the two transforms at X^epsilon thus has tail
O(X^-150) even with fixed polynomial factors and summing the
tail: the derivative costs are exp(O(l^2)), including the
Gevrey factorials. Increasing 300 by a fixed factor is harmless.
Subsequent separation of smooth functions in the scaled variables
of the retained ranges costs X^O(epsilon) times fixed log powers,
by a fixed number of derivatives. Use smooth cutoffs equal to
one on the retained ranges to avoid any moving hard boundary.
* The 121-slot identity, first assignments, Perron integrals,
dyadic counts, prefix comparison, g,m,m',n,n' harmonic sums,
frequency multiplicities and simultaneous projection in SMS
sections 2-4 use only fixed powers of divisor functions and L,
hence E. The small changes from doubled bins are O(1/log T)
in the exponents, negligible against eta. The inequality
2(b0-e)<c still follows by the gap 2delta-3eta-O(1/log T).
* On the genuine long-variable remainder SMS section 5 uses
fixed kappa>0 and fixed power slack. Choose kappa first, small
against its absolute margins; for all sufficiently large X,
eta<kappa/100. Its fixed-epsilon estimates remain valid. There
are no constants depending on a moving spectral epsilon here.

Thus the critical error relative to X is at most
 exp(C2 L/l) X^(C3 epsilon) T^(-eta/4)
for absolute C2,C3, apart from fixed power errors. First take
c0 with C3 c0<.01, then C0>2000(C2+1), and restrict to large
enough X that delta<=.05 and all fixed comparisons above hold.
This absorbs the error even with any fixed log power. The axis
bounds now prove the claimed positive projection uniformly.
BlueHarperJoin can take z=delta, so (delta+1/L) l=O(1) on the
opposite short-charge vector. This is a paper-level extension;
it is not a proof of all of BlueMirrorAssembly (1) or a Lean
formalization of the spectral estimates.

