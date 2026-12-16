# The signed short-shift local term for all long prime pairs

Paper theorem, 2026-12-12. No conjecture on prime correlations is
assumed here. The theorem treats the whole arithmetic local-density
model, not the unknown discrepancy of the actual prime pairs. In
particular it does not prove the centered-triangle conjecture.

## 1. Definitions and result

Use L=log N, positive integral N sufficiently large,
N^eps <= H <= N^(1/6), K=N/H, for fixed 0<eps<1/6.
Use bounded F supported on [1/L^2,3/2] of uniformly bounded variation
and fixed V smooth compactly supported in (1,2). Write e(t)=exp(2 pi i t),
Vhat(u)=integral V(t)e(-tu)dt, w(h)=Vhat(-h/(4H)).
The signed weight here is complex; no absolute value is imposed
on the short shifts. Let 1<=P<=N^(11/12)/H. The usual cuts P0,P6,
and P28 in their respective ranges are included; so are cuts at and
well above sqrt(N). Set B=floor(N^(1/4)).

For m,n>=2, r=N+h, |h|<=B, define
  T_mn(r;P) = sum_{p,q>P prime, mp+nq=r}
                  log p log q F(mp/N) F(nq/N),
  I_mn(r;P) = (1/(mn)) integral_{x>mP, r-x>nP}
                               F(x/N) F((r-x)/N) dx,
  S_mn(r) = sum_{d>=1} c_d(r) c_d(m) c_d(n)/phi(d)^2,
where c_d(u)=sum_{a mod d, (a,d)=1} e(au/d) is the real Ramanujan sum.
The order of p,q matters. Equal-prime terms are included for the moment.
There are no floors implicit in the integral itself: it is a continuous
comparison measure, NOT an asserted approximation to T_mn.

The main result is
  M(P) := sum_{|h|<=B} w(h) sum_{m,n>=2} I_mn(N+h;P) S_mn(N+h)
       <<_eps N L.                                                   (1)
In fact put C_F=integral F(t) F(1-t)dt. Then uniformly in P,
  M(P) = N C_F sum_{|h|<=B} w(h)
                 sum_{d>=2} c_d(N+h) (Lambda(d)+mu(d))^2/phi(d)^2
               + O_eps(N^(1-1/32)).                                  (2)
Thus the local comparison term is independent of the prime threshold
to power accuracy, even across sqrt(N). This is for the entire sum
over m,n, not an estimate for the sum of their absolute errors.

## 2. The gcd, forbidden residues, and what is not being assumed

Use c_d(u)=sum_{b|d, b|u} b mu(d/b). For fixed m,n and nonzero r
the series for S_mn is absolutely convergent: for instance
|c_d(m)|<=sum_{b|m} b, likewise n, and phi(d)>=c_eta d^(1-eta).
The Euler product gives the exact normalized local density.
Let g=gcd(m,n). If g does not divide r then S_mn(r)=0, just as T_mn=0.
Otherwise write m=g a, n=g b, r=g t. Then
  S_mn(r) = g product_{l prime} (1+c_l(t)c_l(a)c_l(b)/(l-1)^2).      (3)
Indeed at l with v=v_l(g), terms of order l^j for 0<=j<=v
sum to l^v 1_{l^v|r}; for j>=v+2 at least one cofactor Ramanujan
sum vanishes. At j=v+1, c_{l^(v+1)}(g u)=l^v c_l(u).
If l^v does not divide r this last r-factor is zero as well.

At l|ab the factor in (3) is zero if l|t, otherwise l/(l-1).
At l not dividing ab it is l/(l-1) when l|t, and
1-1/(l-1)^2 otherwise. Equivalently the factor is l/(l-1)^2
times the number of pairs of nonzero residues solving ax+by=t mod l.
The multiplier g in (3) is essential: lattice parametrization of
mp+nq=r has step n/g in p, hence the x=mp spacing is mn/g.
No primes dividing a cofactor have been removed from T_mn. Even when
the local comparison vanishes but such exceptional actual solutions
exist, they are included in the discrepancy. In the DirectTail range
P>=P0 they have small total cost, as shown separately below.

## 3. Aggregation and the exact harmonic identity

For x,y real write
  A_d(x;P) = sum_{2<=m<x/P} c_d(m)/(m phi(d)).
For each h, summing the continuous local model over both cofactors
and then d gives exactly
  sum_d c_d(N+h) integral F(x/N) F((N+h-x)/N)
                                     A_d(x;P) A_d(N+h-x;P) dx.       (4)
The sums in m,n are finite by support and the prior absolute convergence
permits this rearrangement. The strict integer upper cutoff is
M=ceil(x/P)-1. On the support x>=N/L^2 we have
M>=H N^(1/12)/(2L^2) for large N, identically for the second argument.

Use harmonic numbers H_j=sum_{1<=k<=j} 1/k, H_0=0. At d=1 the
answer is H_M-1. For all d write d=q s, q=rad(d). The divisor formula
and the substitution m=b k give the EXACT identity
  phi(d) A_d(x;P)
   = sum_{b|d} mu(d/b) H_{floor(M/b)} - mu(d)
   = mu(q) sum_{e|q} mu(e) H_{floor(M/(se))} - mu(d).                  (5)
The -mu(d) removes m=1. No squarefree assumption is made on d.
For d>1, d<=Y=H N^(1/24), every b<=d is <M. Using
H_{floor(M/b)}=log(M/b)+gamma+O(b/M), the constant and log M
cancel and sum_{b|d} mu(d/b) log b = Lambda(d). Thus
  phi(d) A_d = -Lambda(d)-mu(d)+O(sigma_1(d)/M)
             = -Lambda(d)-mu(d)+O(N^(-1/24+o(1))).                  (6)
The second estimate uses sigma_1(d)<=d tau(d), uniformly in our range.

Here are absolute bounds that justify the approximation before any
appeal to cancellation. For r=N+h in the stated interval and any
fixed sufficiently small eta>0,
  sum_{d>Z} |c_d(r)| tau(d)^2 / phi(d)^2 <<_eta tau(r) Z^(-1+eta)
                                                                  (7)
for Z>=1. Indeed bound the factors other than c_d by O_eta(d^(-2+eta))
using the elementary divisor bound with smaller exponents. Sum over
b|r, d=bj using the divisor formula. Each b contributes at most
C_eta b^(-1+eta) min(1,(Z/b)^(-1+eta)) <= C_eta Z^(-1+eta).
The same proof permits any fixed extra power of log(2d) on the left.
Trivially |phi(d) A_d| << L tau(d) on the support by (5).
It follows that the joint d>Y tail in (4), or in the infinite model
in (2), costs O(N H Y^(-1) N^o(1)), because sum_h |w(h)| << H.
For d<=Y the coefficient error in (6) is more precisely
O(L d tau(d)/(M phi(d)^2)) for the product of the two A's.
Using
  sum_{d<=Y} d |c_d(r)| tau(d)/phi(d)^2 <= N^o(1)
(by the divisor formula, sum over b|r and the harmonic sum over j<=Y/b),
its integrated and shift-summed cost is
  << N H N^o(1)/min M <= N^(1-1/12+o(1)).
In particular one must not simply multiply the uniform error in (6)
by H without the weighted divisor bound.

## 4. The zero mode, endpoints, and localization

For d=1 put f(x)=F(x/N) A_1(x;P). Then ||f||_infty+Var(f)<<L:
the harmonic staircase is monotone and O(L) on the support, and
may be clamped to the support endpoints outside. The translation bound
||f(.+h)-f||_1 <= |h| Var(f) (sum the increments of its variation measure)
shows
  integral f(x) f(N+h-x) dx = integral f(x) f(N-x) dx + O(|h| L^2).
Poisson gives sum_{h in Z} w(h)=4H sum_{j in Z} V(4Hj)=0.
The omitted |h|>B tail is O_A(N^(-A)) for any A since B/H grows
at least as N^(1/12) up to constants. Consequently the d=1 cost is
O(H^2 L^2+1). This argument accounts for every change of the integer
cutoff with h. For d>1 after (6), the difference between the F integral
and N C_F is O(|h|) by the same translation argument. Formula (7)
bounds the resulting total by O(H^2 N^o(1)). These estimates and
Section 3 prove (2); N H/Y=N^(1-1/24), leaving room for 1/32.

## 5. Bounding the universal signed term

It suffices by (7) to take 2<=d<=Y, so the sum over h may now be
extended to all integers with superpolynomially small error (all
remaining coefficients have polynomial growth). Do NOT extend through
r=0 before truncating the infinite d-series. Poisson gives exactly
  J_d=sum_h w(h)c_d(N+h)
     =4H sum_{a>=1,(a,d)=1} V(4Ha/d) e(-Na/d).                       (8)
To check the sign, use c_d(N+h)=sum_a e(-a(N+h)/d); apply Poisson to
Vhat(-h/(4H))e(-ha/d) and unfold the residue representatives.
Thus J_d=0 for d<=2H and |J_d|<<d otherwise. The part with the
bounded square of mu costs O(L), since
  sum_{d<=Y} d/phi(d)^2 << 1+log Y.
Indeed expand (d/phi(d))^2 as a nonnegative sum over squarefree divisors
with local weight (1-1/l)^(-2)-1=O(1/l); summing harmonically gives
a convergent product after division by the divisor. We may majorize
(Lambda+mu)^2 by 2 Lambda^2 + 2 mu^2. The contribution of prime powers
d=p^j>2H, j>=2 is O(L^3/sqrt(H)) by dyadic counting. For d=p>2H the
coprime condition in (8) is automatic and summation by parts yields
  |J_p| << p min(1, H/(p ||N/p||)).
Here ||.|| is distance to an integer and the minimum is 1 at zero.

For clarity we prove the prime-density bound used to sum this estimate.
For N^eps<=R<=Y, 0<=u<=1/2 one has
  #{R<p<=2R : ||N/p||<=u} <<_eps R (u+N^(-c_eps))/L.               (9)
For integers divisible by b<=N^(eps/4) in that box the count is
2u R/b + O_eps((R/b)N^(-c0)) uniformly for a fixed c0>0.
Indeed x~R/b=M0>=N^(3eps/4), and for f(x)=aN/(bx), 1<=a<=N,
the derivative of a fixed even order j>10/eps has size comparable to
lambda=(aN/R) M0^(-j), with constants depending only on j.
Thus lambda<<N^(-1), lambda M0^j>=N/R>=N^(19/24), and the three
terms in the fixed derivative estimate of J. Arias de Reyna,
https://arxiv.org/abs/2407.02094 (the theorem in the abstract),
are negative powers of N. The Erdos--Turan discrepancy inequality with
N frequencies proves the count; closed endpoints can be treated by
enlarging or shrinking the test intervals and taking limits.

To restrict to primes choose z=N^kappa with
0<kappa<min(eps/8,c0/8). Put
  G0=sum_{l<=z} mu(l)^2/phi(l) >> log z,
  y_l=mu(l)/(phi(l) G0) for l<=z, and y_l=0 otherwise,
  lambda_d=d sum_{l<=z,d|l} mu(l/d)y_l.
The lower bound follows from the positive density of squarefree
integers and partial summation (the elementary union bound on p^2
suffices). We have lambda_1=1, |lambda_d|<=z by the trivial count
of l, and sum_{d:j|d} lambda_d/d=y_j by inversion. Majorize the prime
indicator on this box by (sum_{d|n} lambda_d)^2. On expansion the
main form is sum_{d,e} lambda_d lambda_e/lcm(d,e)=sum_j phi(j)y_j^2
=1/G0, by the divisor expansion of gcd(d,e). The error is
O(R N^(-c0) z^4); the moduli are <=z^2. This proves (9), reducing c_eps
if needed. For u>1/2 just use Chebyshev.

On R<p<=2R take u=sqrt(H/R). Count primes inside by (9), and outside
use H/(p ||N/p||)<=sqrt(H/R). Their contribution to
sum_p Lambda(p)^2 |J_p|/phi(p)^2 is
  <<_eps L (sqrt(H/R)+N^(-c_eps)).
This sums geometrically plus a vanishing error over the dyadic R>=2H.
This proves (1).

## 6. Exact remaining estimate for the true primes

For the smooth band of FullBand6.md let P=P6 or, when available, P28.
Expanding the signed square of the long-prime tail gives
  [R_P,R_P] = M(P)
      + sum_{|h|<=B} w(h) sum_{m,n>=2}
                     (T_mn(N+h;P)-I_mn(N+h;P) S_mn(N+h))
      + O_A(N^(-A)).                                                  (10)
Indeed the quarter-period discrete kernel is sum_j Vhat(jK-h/(4H)).
Since -N<h<=2N on its support, only j=0 matters; the remaining
translates and |h|>B are negligible even with all polynomial factors.
All sums are finite on the T side. Terms p=q cost O(N H L^2/P)
by the equal-label estimate of FullBand6.md, so restricting to
different prime labels also preserves the desired bound.
Furthermore, if p divides the other cofactor n, then p|N+h;
similarly q|m implies q|N+h. For fixed r~N and p>P dividing r there
are <=2N/p possibilities for m, and for each m the number of possible
q>P dividing r-mp>0 is O(1), since P>=P0. There are O(1) such p|r.
Thus these exceptional terms also cost O(N H L^2/P) in total,
including all cases where a reduced local obstruction is evaded by an
actual exceptional prime. Other local obstructions at 2 cannot be
evaded since P>2. The exact discrepancy in (10) includes all of them.

Consequently in the band of FullBand6.md, the precise missing estimate
is the O_eps(N L) bound on the second term on the right of (10), with
the signs across m,n,h retained. Neither the model estimate (1) nor
its derivation asserts a Hardy--Littlewood approximation. At m=n=2,
for example, the true sum is already an ordinary weighted binary
Goldbach count at r/2 for even r. Demanding small absolute errors for
every coefficient pair separately would impose extra conditions not
required by (10). The usual RH cumulative formula of Languasco and
Zaccagnini (stated as Theorem 1 in Goldston--Yang,
https://arxiv.org/pdf/1601.06902) has an N log^3 N error term and a
different unweighted cumulative setup; it does not by itself supply
the signed, cofactor-averaged O(N log N) discrepancy here. No proof
of that missing estimate is claimed.
