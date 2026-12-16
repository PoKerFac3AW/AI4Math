# Equal prime thresholds on every power-separated shell

Paper theorem, ordinary RH. This combines the genuine prime Mellin
change in lane5/HalfPrimeBridge.md with the signed reciprocal multiplier
of FarCofactor.md. No GRH, no assumed prime-pair asymptotic and no
average in the center. It is a bridge, NOT an upper bound for the
remaining coprime term.

Fix 0<delta<1/2, 0<nu<delta/4 and C>=64 constant. Let
  K^delta<=M<=K^(1-delta),     P=K/(C M K^nu).
In particular P grows by a fixed power, although M may exceed sqrt K.
Use fixed b smooth compactly supported in (0,1), omega smooth zero
through 1 and one from 2, h(m)=varphi(m/M)/M with fixed smooth
varphi supported in 1<=|m|/M<=2. Put e(v)=exp(2 pi i v) and
  T_d(m)=sum_p log p omega(p/P) b(dp/K) e(mdp/K),
  S_m(K)=sum_n (Lambda(n)-1) b(n/K) e(mn/K).
For some c=c(delta,nu)>0, uniformly at each sufficiently large K,
  integral h(m)e(-m) S_m(K)^2 dm
    = integral h(m)e(-m) sum_{d,e>=2,(d,e)=1} T_d(m) T_e(m) dm
          + O(K^(1-c)).                                                   (1)
Both indices are <K/P=C M K^nu and the prime threshold is the SAME.
The test must be smooth in m, with both factors in the same orientation.
No claim is made for an absolute value inside the final m integral.

## 1. The actual Mobius expansion and small divisors

Put L_g=sum_{g|d} T_d, including d=1 exactly when g=1; g<=K/P.
The coprime sum equals
    (L_1-T_1)^2 + sum_{g>=2} mu(g) L_g^2.
Use shell norm squared M^(-1) integral_{M<=|m|<=2M}|.|^2 dm.
For g<=K^nu, X=K/g>=C M P. Hence the proof of HalfPrimeBridge (4)
applies verbatim to give
    ||L_g||_M <<_epsilon K^epsilon (K/g)^(1/4) M^(1/4).                    (2)
To specify the enlarged range: the full Lambda convolution is the
smooth sum with log n at scale X, negligible by Poisson since X/M>=C P.
All removed n<=2P have cofactor scale X/n>=CM/2 and are likewise
negligible. Only powers p^j, j>=2, remain. The Mellin line 1/4+eta
with eta fixed sufficiently small bounds the smoothly truncated
prime-power polynomial there by O_eta(log^2 K) on |t| comparable
to M: j=2,3 use the smooth RH formula at j(1/4+eta)>1/2, j>=4
converges absolutely. The zeta factor costs M^(1/4) K^epsilon by
the functional equation and RH. Plancherel in m and log x as in
HalfPrimeBridge gives (2). These steps need only polynomially large
P and the displayed scale comparison, not M<=sqrt K.

Also ||T_1||_M << sqrt K log K and ||T_1-S_m(K)||_M << K^(1/4) log K
by SmoothAsymmetricCoprime §A: the smooth cutoff is identically one
on this input, the unweighted sum is negligible since K/M>=K^delta,
and compact test Plancherel for the low powers imposes no upper
restriction on M beyond that comparison. Thus the error at g=1
is O_epsilon(K^(3/4+epsilon) M^(1/4)), and all 2<=g<=K^nu together
cost at most O_epsilon(K^(1/2+nu/2+epsilon) M^(1/2)), both power savings.

## 2. The direct Mellin representation on the large divisors

Work with m>0, reflecting the other shell by conjugation of the
profiles. For any g>K^nu with g<=K/P use the *prime-only* polynomial
  A(s)=sum_p log p omega(p/P) xi(p/K) p^(-s),
where xi is a fixed smooth cutoff equal to one through 1 and zero
from 2. The added upper cutoff is exact on the support. With
sigma=1/2+eta for a sufficiently small fixed eta>0, write
  L_g(m)=(2 pi)^(-1) integral_{t in I}
       (K/g)^(sigma-it) Z(t) B_m(t) dt + O_J(K^(-J)),                     (3)
  I=[c_b M,C_b M],   Z(t)=zeta(sigma-it) A(sigma-it),
  B_m(t)=integral_0^infty b(x) x^(sigma-1-it) e(mx) dx.
The interval is chosen with fixed extra margins depending only on
the compact support of b. Start with Mellin inversion of the smooth
test and sum d/g to give zeta. The contour crosses only the pole of
zeta at 1, whose B_m factor is rapidly small. Outside I the logarithmic
phase derivative is separated by a constant times M+|t|, hence the
omission is negligible even with trivial polynomial bounds. These
estimates do NOT require K/g>M on the large-divisor side.
On I, uniformly,
    |Z(t)| <<_{eta,epsilon} K^epsilon.                                     (4)
Indeed zeta is subpower on this line under RH. Split A over smooth
doubled blocks of size Y between constant multiples of P and K.
For the main prime-power formula use the test
x^(-sigma+it) times the cutoff, whose zero contribution is bounded
by C Y^(1/2-sigma) sum_gamma(1+|gamma+t|)^(-2) after two integrations
in log x of the combined phase. The pole is negligible by large t,
the rational term negligible by support; the higher powers removed
cost O(Y^(1/2-sigma)) by Chebyshev. Thus A<<_eta log^2 K. This is the
argument for (3) in HalfPrimeBridge, which again does not require
M<=sqrt K.

## 3. A continuous Hankel operator and no square-root cofactor loss

Split K^nu<g<=K/P into doubled intervals g~G, allowing partial endpoints.
On each such interval t,t' in I are the two positive Mellin heights.
The stationary calculation (2) of FarCofactor applies with gamma,gamma'
replaced by t,t' and exponent -1/2 replaced by sigma-1; all supports
stay in a compact positive interval. More explicitly, for r=t+t',
   integral h(m)e(-m) B_m(t) B_m(t') dm
    = exp(i[-t log t-t' log t'+r+r log(2 pi)])
      M^(-3/2) exp(i[r log(r/(2 pi))-r]) F(t/M,t'/M),                     (5)
with uniformly bounded smooth seminorms of F. The two x substitutions
x=t z/(2 pi m) and its companion leave the phase r log(2 pi m)-2 pi m,
whose value at m=r/(2 pi) is r log r-r. This checks the r log(2 pi)
in the separable phase. The signed square-root changes in FarCofactor
§2 prove uniform derivative bounds with no unsummed saddle remainder.
Expand F on a slightly enlarged fixed smooth box in an absolutely
convergent Fourier series of bounded total coefficient norm.

After inserting (3) twice, the factor K^(2sigma) times each of the
resulting bilinear integrals has independent single-variable inputs
of L2 norm << K^epsilon sqrt M by (4); all the individual phases
including K^(-it) have modulus one. The only joint kernel is
  H(r)=M^(-3/2) psi(r/M) exp(i[r log(r/(2 pi))-r])
        sum_{g~G} mu(g) g^(-1-2eta+ir),
where psi is smooth compactly supported in (0,infinity), one on I+I
after scaling by M. By Fourier Plancherel, the norm of a bilinear
kernel H(t+t') on continuous L2 is at most sup_xi |Hhat(xi)| in the
angular convention of FarCofactor. We claim
   sup_xi |Hhat(xi)| << M^(-1) G^(-kappa)                                 (6)
for a fixed positive kappa depending only on delta,nu. This is a
signed estimate in g BEFORE taking the operator norm.

For completeness check the changed upper support on g. As in
FarCofactor §4 the saddle is r0=2 pi exp(xi)/g and the resulting
phase is e(-exp(xi)/g). Outside |xi-log(MG)|<=C_b' integrate by
parts to get arbitrary powers of M; inside use its smooth saddle
amplitude with derivatives bounded and error O(M^(-2)) per g before
its weight. Here F0=exp(xi)/G is comparable to M, and
  G^(3/4) << M << G^(1/nu+1)
since G<=CM K^nu, M>=K^delta, nu<delta/4 and G>>K^nu.
The proof of the reciprocal Mobius estimate in FarCofactor §3
extends to this interval: in its Type II calculation retain pairs
|y-y'|>=Y G^(-.025) instead of exponent .05. The new parameter is
at least a constant times G^(.75-.025), which exceeds G^.7 for large
G; the removed pairs still save a fixed power. In Type I the parameter
is comparable to F0 and exceeds G^.7 directly. No derivative order
depends on K. Consequently (4) there holds with a possibly smaller
positive kappa. Partial summation with g^(-1-2eta) times the smooth
saddle amplitude costs O(G^(-1-2eta)) in supremum plus variation;
the saddle error is acceptable. This proves (6) independently of eta.

By (3)-(6) the whole doubled g interval contributes
   << K^(1+2eta+2epsilon) G^(-kappa).
Choose eta and epsilon so small that 2eta+2epsilon<nu kappa/2.
There are O(log K) intervals. Combining with §1 proves (1).
The middle coprime discrepancy is not removed by this estimate.
The conclusion is restricted to smooth shells in the displayed range;
the constants need not remain bounded as delta or nu tends to zero.

