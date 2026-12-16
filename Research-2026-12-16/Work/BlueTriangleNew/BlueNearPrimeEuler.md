# Near-prime Euler model: even the entire right-half-plane zero list is insufficient

Paper countermodel assuming ordinary RH for the genuine zeta function.
This is NOT a counterexample for the genuine Lambda or the frozen
Goldbach statement. It identifies missing information in a possible
abstract proof. Unlike the shell tests, the conclusion below concerns
the exact sharp inclusive triangle, with no masks.

There exists a single generalized Euler product Z(s) over the usual
primes with positive real Dirichlet coefficients, absolutely convergent
for Re s>1, such that

* Z/zeta is holomorphic and nowhere zero on Re s>0. Thus all zeros
  there, including multiplicities, and the simple pole location agree.
  A pole residue is not prescribed.
* For 1/2<=sigma<=2, the logarithm of this quotient and its first
  derivative are O_epsilon((log(3+|t|))^epsilon) and O(log(3+|t|)),
  respectively, for every epsilon>0. Thus the quotient and its
  reciprocal have subpower growth on and right of the critical line.
* The logarithmic derivative coefficients Lambda_Z in -Z'/Z
  are nonnegative, agree with Lambda except at primes, and differ
  there by O_epsilon(p^(-1/2+epsilon)) for every epsilon>0.
  In particular the usual RH prime-number-theorem error survives.
* For infinitely many integers X, writing L=log X, l=log L,
   |sum_{m+n<=X, m,n>=1} (Lambda_Z(m)-1)(Lambda_Z(n)-1)|
                                  >> X L^3/l^3.                  (1)

We do NOT give Z the zeta functional equation, finite-order control
to the left of the critical line, or the exact local Euler factors.
In particular a zero-only explicit formula requiring contour control
to the left cannot be applied to Z just from these properties.

## 1. One block and the exact boundary resonance

Choose a real nonnegative smooth bump b supported in (.49,.51),
positive at .5, with derivatives bounded by C^(n+1)(n!)^2.
For example a translated and rescaled product of exp(-1/x) on
positive x with its reflection suffices: Cauchy on a circle of
radius x/2 gives n! (2/x)^n exp(-c/x) and optimize in x.
For a sufficiently large integer X, put
   R=X^(1/l),  Q={4^j: R<=4^j<=R^2},
   c_q(x)=cos(2 pi q(x-1/2)+pi/4),
   a_p=b(p/X) (log p/L) sum_{q in Q} (L^2/l) sqrt(q/X) c_q(p/X).
In particular max |a_p| <= X^(-1/2+o(1)) and |Q| comparable to L/l.
The quadratic term from this block satisfies
                sum_{p+p'<=X} a_p a_p' >> X L^3/l^3.             (2)

Here are details including the endpoint. For q,r in Q, remove the
weights log p and log p' by RH partial summation, replacing both prime
measures by ordinary Lebesgue measure. For the inner variable the
smooth amplitude cut at X-p has variation O(1+r), uniformly in p;
the outer integral has variation O(X(1+q)) because its moving upper
limit contributes O(X) over the whole interval. Chebyshev's bound
and the RH error O(sqrt X L^2) for theta therefore give
  sum_{p+p'<=X} log p log p' b(p/X)b(p'/X)c_q(p/X)c_r(p'/X)
    = X^2 J(q,r)+O(X^(3/2) L^2 (1+q+r)),
  J(q,r)=int_{x+y<=1} b(x)b(y)c_q(x)c_r(y) dx dy.
These errors are negligible even after weighting and summing:
they total at most X^(.5+o(1)).

In J put z=x+y-1<=0. The difference-frequency cosine is negligible
to arbitrary powers of q+r by integration by parts in x at fixed z.
The sum-frequency cosine likewise gives O_n(max(q,r)^(-n)) when
q!=r by lacunarity. For q=r it yields
  (1/2) int_{z<=0} B(z) cos(2 pi q z+pi/2) dz
       = B(0)/(4 pi q)+O(q^-2),  B(z)=int b(x)b(1+z-x) dx.
The boundary sign is positive, B(0)>0. The diagonal hence gives
a positive constant times X L^2/l^2 per carrier. The off-diagonal
cost relative to that per-carrier scale is O(|Q|^2/R^2) using
three integrations. This proves (2) without a smooth cutoff in X.

Take an infinite sequence of such X, each more than ten times the
previous, with the frequency bands [R, R^2] separated by factors
of at least 100 between stages. Keep the perturbation at each
new block equal to r_X a_p where r_X is selected from {-1,0,1}.
The exact real triangle at this X is a quadratic in r_X with
quadratic coefficient (2), irrespective of all earlier choices.
By the second difference one of these three values attains at
least half of (2) in absolute value. Later blocks cannot change
this triangle. Write e_p for the resulting fixed perturbations,
zero elsewhere. This proves (1) at the coefficient level.

## 2. An analytic Euler product with the same zeros

Define for Re s>1
  Z(s)=zeta(s) exp D(s),     D(s)=sum_p (e_p/log p) p^-s.
At p the local factor is exp((e_p/log p)x)/(1-x), x=p^-s.
Every Taylor coefficient is positive, since for negative e_p
the partial sums of the alternating exponential series are
at least 1-|e_p|/log p>0. Differentiating the logarithm shows
exactly Lambda_Z(p)=log p+e_p and unchanged higher powers.
For the PNT note directly sum_{p<=x}|e_p|=O_epsilon(x^(.5+epsilon));
the sharper signed bound O(sqrt x log^2 x) follows below.

We verify continuation and growth explicitly. For j=0,1 the q part
of (-d/ds)^j D(s) on one block is a sum over primes with weights
log p, times
  sqrt(q/X) X^(-s) L^j/l
and smooth test at x=p/X equal, apart from a sign, to
  b(x) (log(Xx)/L)^(j-1) x^(-sigma-it) c_q(x).
Indeed the log p in the prime measure must be removed once.
Uniformly on 0<=sigma<=2 the size of this block part is
 << (L^j/l) [
    X^(.5-sigma) sqrt(q) |W(1)|
    + X^(-sigma) q log^2(3+X+|t|) ],                             (3)
where W is the Mellin transform of the displayed test. In fact
the logarithm squared in the second term can be replaced by
log(3+q+|t|)+L^2. To check this, add prime powers at cost
O(sqrt X L^2) before normalization. Mellin inversion against
-zeta'/zeta, shifted to -1, gives X W(1), the nontrivial zero
sum, and the integral on the new line. On -1<=a<=2,
  |W(a+i gamma)| << q^(-1/2)
by the second derivative test in log x for each exponential;
for |gamma-t|>=100q the bound is O_n((1+|gamma-t|)^(-n))
by fixed-order integrations by parts. Thus RH and the ordinary
unit-interval zero count bound give O(sqrt(X q) log(3+q+|t|))
for the zeros with multiplicity. The line integral is
O(X^-1 sqrt q log(3+q+|t|)) by the functional equation of zeta.
These shifts concern only genuine zeta and a compact smooth test,
so may be made at heights avoiding the zeros.

For fixed bounded t the pole transform W(1) is O(X^-3) on
sufficiently large blocks: integrate each additive exponential
in x n=ceil(4l) times. Derivatives of the remaining amplitude
are bounded by C_t^(n+1)(n!)^2 by the Gevrey estimate above
and ordinary Cauchy estimates on the analytic factors.
Thus the cost is exp(O_t(l log(2l))) q^(-n) << X^-3.
Since q<=X^(2/l), (3) now proves locally uniform convergence of
the full blocks on Re s>0 (use absolute convergence to the right
of 1). Exponentiating proves the continuation and zero claims.

For growth on 1/2<=sigma<=2 put V=log(3+|t|). Sum blocks with
X<=V^10 trivially: their contribution, including a derivative,
is at most V^o(1) as V grows, by the absolute bound per block
X^o(1) and geometric spacing. For X>V^10 the second terms of
(3) are summably O(1), using q<=X^o(1), V<=X^.1. For the pole,
unless |t| is comparable to q within fixed factors [.1,100],
the phase derivative in log x has magnitude >> q+|t|; integration
by parts three times saves (q+|t|)^(-3). The resulting series
converges uniformly since q>=exp(L/l). At most an absolute number
of q remain by lacunarity and separated blocks. For these use
|W(1)| << q^(-1/2), paying O(L^j/l), which for j=1 is O(V)
as log q>=L/l. This proves both growth assertions.

Finally a prefix within one block in sum e_p is bounded directly
by partial summation against theta(x)=x+O(sqrt x log^2 x):
per q it is
  << (L/l) sqrt(q/X) [X/q+sqrt X L^2(1+q)].
This is O(sqrt X/L^3) even summed over q for large X. Summing
blocks gives the claimed PNT error. The actual arithmetic input
in the original problem has not been changed by this countermodel:
the point is exactly that these weaker properties do not specify it.

