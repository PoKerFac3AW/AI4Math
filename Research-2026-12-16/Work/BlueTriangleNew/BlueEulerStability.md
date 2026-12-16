# The positive converse: a left-line stability theorem for the sharp triangle

Paper theorem. Write f(n)=Lambda(n)-1 and
  S_g(N)=sum_{m,n>=1, m+n<=N} g(m)g(n).
Assume ordinary RH for f. Let a(n) be any real or complex perturbation
whose Dirichlet series F(s) converges absolutely at some c>1,
extends holomorphically across the closed strip sigma<=Re s<=c,
sigma=1/2-delta, 0<delta<1/2, and has polynomial growth on the strip.
It suffices that on the left edge, for T>=2,
  int_{T<=|t|<=2T} |F(sigma+it)|^2 dt
                << T^(1+2 delta) log^2(2T).                       (1)
Then
           |S_{f+a}(N)-S_f(N)| << N log^2(2N).                    (2)
Thus these two sharp log-square questions are equivalent.
The pointwise bound T^delta log(2T) on the left edge suffices.
No hypothesis on a(n) at the sharp endpoint is needed.

For a second Euler model with the same pole and zero multiplicities
use F=-(log(Z/zeta))'. The pole cancellation alone does not imply
(1). This theorem is not a proof of a bound for either triangle
separately. Its role is to isolate the growth input not encoded
by a list of zeros or a right-edge bound.

## 1. Mellin control of increments

Set A(x)=sum_{1<=n<=x} a(n), zero for x<1. In the log coordinate
u=log x the Fourier transform (convention exp(-i t u)) of
exp(-sigma u) A(exp u) is F(sigma+it)/(sigma+it) in L2.
Indeed on the line c this follows by absolute convergence.
Testing against any compactly supported smooth function of u,
shift the line to sigma: the transform of the test is rapidly
decreasing on the closed strip, and polynomial growth suffices.
The left-line inverse exists in L2 by (1) and 2 delta<1. Equality
as distributions identifies the actual locally integrable prefix
function almost everywhere; values at jumps are irrelevant here.

For 0<r<=2, the transform multiplier for A((1+r)x)-A(x) is
(1+r)^(sigma+it)-1, of modulus O(min(1,r(1+|t|))).
Plancherel and dyadic summation give
 int_0^infty |A((1+r)x)-A(x)|^2 x^(-2 sigma) dx/x
                 << r^(1-2 delta) log^2(4/r).                    (3)
Indeed the cost per T is
 min(1,r T)^2 T^(-1+2 delta) log^2(2T),
geometrically summable from the breakpoint. The prefix itself
has bounded norm in this same measure.

## 2. Additive increments with no pointwise loss

For integer 1<=h<=N we obtain
 int_{-h}^{3N} |A(x+h)-A(x)|^2 dx
           << N h^(1-2 delta) (1+log(N/h))^2.                    (4)
The interval [-h,h] costs O(h^(1+2 sigma)) by the prefix norm.
On M<=x<=2M, M>=h, insert A(x+t) for h<=t<=2h and average in t.
The squared difference is bounded by twice the sum of
|A(x+t)-A(x)|^2 and |A(x+t)-A(x+h)|^2. Integrating both, putting
y=x in the first and y=x+h in the second, and changing t to
r=(x+t-y)/y gives the upper bound
  O(M/h) int_0^(2h/M) int_M^(3M) |A((1+r)y)-A(y)|^2 dy dr.
Apply (3), paying M^(1+2 sigma) for the measure change. The result
is O(M h^(1-2 delta)(1+log(M/h))^2), since 2 sigma=1-2 delta.
Sum doubled M. For integer h the integrand is constant between
successive integers, so (4) is also the exact discrete window
bound with the inclusive integer convention.

Let t0=exp(-1/N), let w equal one up to N and decrease linearly to
zero by 2N on the positive axis, and put v(n)=t0^n w(n).
With D_h b(i)=sum_{j=0}^{h-1} b(i-j), (4) implies
 ||D_h(v a)||_2^2 << N h^(1-2 delta) (1+log(N/h))^2.             (5)
Indeed summation by parts on these windows gives an endpoint
multiple of D_h a and h-1 shorter partial windows with weights
O(1/N); extend v constantly to the left of 1 for this purpose,
and restrict to 1<=i<=3N. Minkowski suffices because
s^(1/2-delta)(1+log(N/s)) for 1<=s<=h is bounded by a
delta-dependent constant times its value at h.

## 3. Shellwise transfer, not global Cauchy

Write P_a(alpha)=sum v(n)a(n)e(-n alpha), likewise P_f.
On N|alpha|<=1 or T<=N|alpha|<=2T with T doubled from 1 to N,
take h=max(1,floor(N/(8T))) and use T=1 on the first block.
The Dirichlet kernel of h terms has modulus >> h there.
By Parseval and (5), on this block in dmu=d alpha/(1/N+|alpha|),
   int |P_a|^2 dmu << N h^(-2 delta)(1+log(2T))^2.
The genuine f has the same bound without h^(-2 delta) by
BlueMirrorAssembly section 1, (2). Exact coefficient extraction
uses multiplier exp(1)e(N alpha)/(1-t0 e(-alpha)); the error
integrand contains 2 P_a P_f + P_a^2. Apply Cauchy separately on
each shell. The costs are at most
    O(N h^(-delta)(1+log(2T))^2).
The h^(-delta) sum is bounded, proving (2). A global Cauchy
step on all frequencies together would lose half a logarithm.

## 4. Why the second-difference example can violate (1) directly

The parameters in BlueNearPrimeEuler can be chosen so that both
|S_{f+a}(X)| and |S_{f+a}(X)-S_f(X)| exceed a constant times
X L^3/l^3 at every selected block. Use five nonzero possible
r_X in [1/5,1] equally spaced. For a real quadratic with leading
coefficient c>0 at most two such points can have modulus below
c/100: otherwise interpolation at three points bounds its leading
coefficient by 3(c/100)/(1/5)^2 < c. Apply to both quadratics,
whose leading coefficients coincide. We may also require that
successive block sizes satisfy X_next >= exp(X).

For this choice one sees failure even of the mean-square bound
(1), for every fixed 0<delta<1/2. Take a carrier q of a block
X and let t run over a sufficiently small fixed interval of
multiples of q about pi q. On sigma=1/2-delta the pole term
of the prime explicit formula in section 2 of BlueNearPrimeEuler
for the derivative has modulus comparable to X^delta L/l.
Indeed the positive exponential has its unique nondegenerate
stationary point t/(2 pi q) inside the region b>0; the negative
exponential has none. Ordinary uniform stationary phase gives
size comparable to q^(-1/2) for the transform; in elementary
terms, change the phase near its critical point to a translated
square by Taylor's formula with nonzero quadratic coefficient,
integrate the constant term by the Fresnel integral, and bound
the remainder by O(1/q) by integration by parts. All remaining
carriers in the same block are separated by factors >=4,
so their pole terms together are o(X^delta L/l) by three
integrations by parts. The block's non-pole errors in (3)
of that note, summed over carriers, are X^(-sigma+o(1)).

Earlier blocks together cost at most X^o(1) by absolute values
and the stronger spacing. For every later block X' the current
|t| is at most log X'. Thus the Gevrey estimate of that note
can be used with n=ceil(5 loglog X') integrations: the added
cost (1+|t|)^n is exp(O((loglog X')^2)) and the transform
is O((X')^-3). The remaining errors are summably negligible
as well. Thus the mean square integral over this t-interval
is bounded below by a positive constant times q X^(2 delta)
(L/l)^2, incompatible with (1) since q=X^o(1). In fact this
continuation has no fixed polynomial bound on the left line.

