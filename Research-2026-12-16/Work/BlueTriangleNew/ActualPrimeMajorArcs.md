# Actual von Mangoldt input: simultaneous noncentral major arcs

This is a paper bound on the original additive transform, not on
an individual regularized gcd projection. Put L=ceil(log(2X)).
Let P(alpha) be the tapered centered von Mangoldt polynomial of
BlueMirrorAssembly section 1. Fix 0<theta<1/6, R=X^theta. Let U
be the union of all arcs
     |alpha-a/q| <= 2 R/(X q),   1<=a<=q<=R,   (a,q)=1.
Then, without GRH or RH,
      int_{U intersect (0,1/L^2)} |P(alpha)|^2 d alpha/alpha
                  <<_theta X L^2.                              (A)
This pays the entire U contribution to the actual signed triangle
at once, not per shell. Ordinary RH, via the small central interval
only, further gives on the complementary middle arcs
      |P(alpha)| <<_theta X^(1-theta/2) L^4.                    (B)
Consequently for each epsilon>0 the contribution where
|P(alpha)| exceeds X^(11/12+epsilon) is within the target.
The lower-amplitude region is NOT estimated by this result.
In particular q=1,a=0 is not included in (A). The constants
can depend on theta; no endpoint theta=1/6 is claimed.

## 1. A primitive-character aggregate with inverse-modulus height

Write A(x) for a smooth interpolation of the taper chi(n)t^n
at n=Xx, supported on [1/(2 L^2),3], uniformly bounded and
with each fixed derivative bounded by a log power, accurate
to O(X^-30) at integers. For example use the interpolation
of MirrorParityProjection section 3: the uniform sup here
also follows from the derivative bound and the spacing 1/X
of its accurate samples. Define
   F_chi(h)=sum_n Lambda(n) chi(n) A(n/X) e(-hn/X),
where here chi denotes a primitive character of conductor r,
including r=1. Put
   f_r=X^(-1) sum_{chi primitive mod r}
           ||F_chi||_{L^2(|h|<=2R/r)}.
We claim
                       sum_{r<=R} f_r <<_theta 1.               (1)

Take Q=X^theta' with theta<theta'<1/6. The smoothed explicit
formula contributes the pole at 1 for r=1 and, with minus
sign, each nontrivial zero rho=beta+i gamma, with expression
   X^rho int A(x) x^(rho-1) e(-h x) dx.
Indeed Mellin inversion against -L'/L permits shifting the
line 2 to -1/2, passing the possible trivial zero at zero as
well. Standard unit-strip zero counting O(log(r(2+|t|)))
allows horizontal limits avoiding zeros by inverse log
distance and the logarithmic derivative there is log-power
bounded. On the left line use the functional equation and
absolute convergence at 3/2 for O(log(r(2+|t|))). On that
line the absolute integral is << X^(-1/2)L^C (1+R/r)
by splitting at C(1+R/r) and integrating by parts in log x
above this height; any trivial zero at zero costs log powers.
Thus these errors total o(X) in the sum of norms: even
O(R^2) characters times R^(.5) L^C suffices. For
|gamma|>Q/r the phase is nonstationary and fixed sufficiently
many integrations by parts in log x give O_A(X^-A) in total
since Q/R is a power and the zero counts are logarithmic
per unit interval. By Plancherel in h the norm per retained
zero is O(X^beta) for beta>=.8 and O(L X^beta) otherwise;
the pole costs O(X). In particular no positive power of
the available h-length is charged per zero.

For beta>.8 use Jutila's log-free density theorem, as stated
in Thorner-Zaman, https://arxiv.org/pdf/2208.11123, (1.1)-(1.4):
for ALL conductors <=Q and heights <=Q, including multiplicity
and any exceptional zero, the count beta>sigma is
  <<_e Q^((6+e)(1-sigma))     (.8<=sigma<1).
Take e so (6+e)theta'<1. Summing X^(beta-1) by strips of
width 1/log X from 1 gives a convergent geometric series.
For .5<=sigma<=.8 we use the elementary bound
  #{r<=Q, chi primitive mod r, beta>=sigma, |gamma|<=Q/r}
        << L^C Q^(6(1-sigma)).                                 (2)
This permits the same summation away from 1 with power saving.
For beta<=.5 use O(Q^2 L) zeros by ordinary counting.
This proves (1) subject to (2).

## 2. Proof of (2)

For sigma<=2/3 the trivial O(Q^2 L) suffices. Conductor 1
alone costs O(Q L), also sufficient to .8. For r~D>0,
r>1, put H=4Q/D. For each primitive character select zeros
with imaginary parts separated by L^2, losing O(L^3) by
unit-interval zero counting. Let Y=Q^2, Z=Q^3 and
  M(s)=sum_{n<=Y} mu(n) chi(n) n^(-s).
Integrate L(rho+w,chi)M(rho+w) Gamma(w) Z^w from Re w=2
to Re w=1/2-beta. No pole is crossed at zero since rho is a
zero and the character is nonprincipal. The Dirichlet series
on the right gives exp(-1/Z) plus terms Y<n<=Z L^2 of
  c_n chi(n) n^(-rho) exp(-n/Z), c_n=sum_{d|n,d<=Y}mu(d),
up to negligible tails. Thus either the latter polynomial
has magnitude >=1/4, or the integral on the new line does.
The latter is restricted to |Im w|<=L at negligible cost
by Stirling and polynomial bounds; Gamma is uniformly bounded
there since beta>=2/3.

We use the hybrid primitive large sieve with cost D^2 H+M0
for a polynomial of length M0 (BlueMirrorHybrid section 2,
formula (2) and proof). The same estimate up to log powers
holds for sampling on the selected ordinates by integrating
the polynomial and its derivative on unit neighborhoods and
using separation. Maximal prefixes cost at most further log
powers by binary partition of the summation interval.
Consequently the first kind of zero, after dyadic subdivision
and partial summation of n^(-beta) on n~M0>=Y/2, has count
   << L^C max_{Y/2<=M0<=Z L^2} (Q^2+M0) M0^(1-2 sigma)
   << L^C Q^(6(1-sigma)),
using sum_{n<=M0} tau(n)^2 << M0 log^3(2M0).

For the second kind, disjointness of the shifted |Im w|<=L
intervals for each character bounds their count by
  << Z^(.5-sigma) sum_{r~D,chi} int_{|t|<=H+L}
          |L(.5+it,chi) M(.5+it)| dt
  << L^C Q^(2+3(.5-sigma)).
Indeed the hybrid large sieve bounds each separate second
moment by Q^2 L^C, after dyadic subdivision. For L itself
truncate at Q^2: the omitted tail is O((1+|t|)r/Q)=O(L)
by periodicity and partial summation. Its squared contribution
is admissible since D^2(H+L)<<Q^2 L. Finally
  2+3(.5-sigma) <= 6(1-sigma)  for sigma<=5/6.
This proves (2) with room through .8, including logarithmic
losses for separation and summing conductor intervals.

## 3. The two coprimality rebates

On a reduced arc write alpha=a/q+h/X. Remove n not coprime
to q from the von Mangoldt sum at pointwise cost O(L^2);
this only removes powers of primes dividing q. The constant
background costs O(q) by bounded variation and the geometric
sum, since alpha is comparable to a/q and alpha<1/L^2.
Expand the remaining additive character in multiplicative
characters modulo q. For a primitive inducer of conductor
r|q its imprimitive Gauss coefficient has modulus at most
sqrt(r)/phi(q), and vanishes unless (q/r,r)=1 and q/r is
squarefree (the standard induced Gauss formula follows by
inclusion-exclusion over the extra primes). Replacing each
imprimitive sum by the primitive one costs O(L^2) per
character before its coefficient; the total pointwise error
including all other replacements is O(R L^2), harmless
even over the whole interval [1/(2R),1/L^2] with d alpha/alpha.
For the main part the L2(dh) norm on this arc is at most
  X/phi(q) sum_{r|q,(q/r,r)=1} sqrt(r) f_r.
By (1) its square is
  << X^2/phi(q)^2 sum_{r|q,(q/r,r)=1} r f_r.
The measure d alpha/alpha is << q dh/(aX). Summing the
positive bound over arcs, and putting q=r l, costs at most
   X sum_{r<=R} f_r (r/phi(r))^2
      sum_{l<=R,(l,r)=1} l/phi(l)^2
      sum_{a<=R,(a,r)=1} 1/a,                                  (3)
where the last sum is independent of l. Both interior sums
are << L phi(r)/r: majorize by all Euler factors at p<=R
not dividing r. In the first case the complete local factor
is 1+p^2/(p-1)^3=(1-1/p)^(-1)(1+O(1/p^2)); in the second it
is exactly (1-1/p)^(-1). Mertens' product estimate and r<=R
give the stated bounds. The two rebates cancel both factors
of r/phi(r) in (3). This is (A), with no log-log loss even
for conductors rich in small primes.

## 4. Complement and the actual amplitude threshold

By Dirichlet approximation with denominator limit floor(X/R)
take a reduced a/q with |alpha-a/q|<=2R/(Xq) and
|alpha-a/q|<=1/q^2. For alpha>2R/X outside U one necessarily
has R<q<=X/R. The classical Vaughan exponential sum estimate
   |sum_{n<=Y} Lambda(n)e(-n alpha)|
     << (Y/sqrt(q)+Y^(.8)+sqrt(Y q)) log^4(2Y)
for q<=Y, and the trivial estimate when Y<q, give (B)
by partial summation with the bounded variation taper,
Y<=2X. The untwisted background is O(1/alpha) there.

For the omitted central range 0<alpha<=2R/X use the RH
estimate sum_{n<=Y}(Lambda(n)-1)<<sqrt(Y) log^2(2Y).
Partial summation gives O(sqrt(X)L^2(1+R)), more than
sufficient for (B). This latter use of RH is unnecessary
if restricting to X alpha>2R. No size claim for the
central **energy** follows. In particular for the original
middle integral any restriction to frequencies having
amplitude >X^(11/12+epsilon) costs O_epsilon(X L^2)
by choosing theta just below 1/6 and using |W|<<1/alpha.
The same proof works for a fixed smooth physical subwindow
including the large-prime interval near X/4. Removing higher
prime powers costs O(sqrt(X) L^2) pointwise for (B) and
in (A) their sharper O(sqrt(X)) l1 bound follows by
Chebyshev on each exponent. For prime-only, noncentered
input the central estimate in (B) is asserted only on the
middle support where K(alpha) is negligible.

This distinguishes extremely concentrated genuine prime
signals from the sign perturbations in MirrorCoprimeObstruction.
It gives no bound of the required order for the remaining
diffuse mass, nor for all power-shell peaks of size sqrt(XT)
when T<=X^(5/6). No Lean verification of this analytic step
is claimed.
