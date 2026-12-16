# Prime-carrier moment removes all but logarithmically smooth gcd charges

Paper result assuming RH and VaughanHarperGram. Work in the
actual signed coprime integral of BlueHarperShortCharge (BSC),
with precisely its moving masks w(q)=gamma(b) 1_{x in I(b)}.
Here q=b x is squarefree, b contains all primes >X^kappa,
x contains the rest, kappa>0 fixed. Require on both sides

   sqrt(X L)<q<=T^theta,   theta<3/4 fixed, T<=X, L=log(2X).

Thus the original lcm test is automatic. For any fixed A>0
choose a sufficiently large fixed C. The conclusion of BSC (1)
holds with the smaller cost

  J0(w)=sum_q |w(q)|^2/phi(q) *
                #{d|x: every prime factor of d is <= L^C}.

Consequently for ALL q in a doubled interval the cost per shell
is O(X L log L), instead of X L^(5/3) (log L)^(1/3). For the
new moving-window examples of BSC we may simultaneously include
O(L/log L) doubled large-prime intervals instead of O((L/log L)^(1/3))
at the desired X L per shell. Indeed the sum of 1/phi(d) over
squarefree d built from primes <=L^C is O_C(log L) by Mertens.
The remaining log L for a full doubled interval is not removed.

## 1. Single out one common prime

Use the exact Mobius projections d|x,x' and E|b,b' of BSC.
Its proof discards d>H with arbitrary log saving, where
  H=exp(C1 L^(2/3) (log L)^(1/3))=X^o(1).
On d<=H with all prime factors <=L^C apply its short vector
bound, giving J0. On the rest let d=m p with p its largest
prime. Thus m<=H, p>L^C, p not dividing m. Split p~P into
doubled intervals. For each m the conditions p>Pmax(m) and
p<=H/m are just interval cuts. Importantly, E is NOT included
in m; it will be kept in a joint vector.

As in BSC section 1 replace b_q by mu(q)/phi(q) and smooth the
logarithmic x cuts at width L^-B, for B fixed large depending
on A. The squared edge bound on this portion is now
O(L^(2-B)+L^(-C/3)) since x>=p>L^C. This is sufficient by
choosing C last. Drop the frequency tails and interpolate the
physical taper as in VHW=VaughanHarperWindows. In particular
all vector errors are small by length slack; dE is still
uniquely specified by m,p,E. Denote the resulting smooth taper
by a(n/X) and put e(t)=exp(2 pi i t).

For fixed p,m,E the projected side is exactly a sum over
q=p r with mE|r, p not dividing r, of
  w(p r) mu(r)/phi(r) times
  [ -(p/(p-1)) sum_n a(p n/X)c_r(n)e(-p n alpha)
    +(1/(p-1)) sum_n a(n/X)c_r(n)e(-n alpha) ],                  (1)
where c_r is the Ramanujan sum; w now denotes the smoothed
version. This follows from c_p(n)=p 1_{p|n}-1 and c_r(pn)=c_r(n).
The rough part of p r is exactly that of r. Keep r squarefree.
We shall retain only the first term and there extend to p|r
as well, evaluating w by the same interval rule even for p^2|p r.

For clarity the errors of these two changes are small in the
summed squared norm with the original normalized shell measure.
VHW gives for the second term O(X L^O(1)/(p^2 phi(mE))).
On the first use the same argument at physical length X/p,
frequency parameter T (p n alpha=T z n/(X/p) when X alpha=T z);
the extra r divisible by p costs O(X L^O(1)/(p^2 phi(mE))).
Indeed its squared G norm is bounded by
  sum_{mEp|r, r<=2T^theta}1/phi(r) << L/phi(mEp).
Here (mE,p)=1. These estimates use the smooth periodic
polynomial, not a fresh rational cutoff: Mellin inversion
and Plancherel of VHW hold even if T>X/p, since the positive
physical variable is scaled to order one and integrated against
frequency of order T. There is no pole: every r in use is
>=sqrt(X L)/(3P)>1. The nonstationary tails can be made
arbitrarily small uniformly. The full squared norm before
these changes is O(X L^O(1)); summing the two error bounds
uses sum_{m<=H,E rough} 1/phi(mE)<<L^O(1) and
sum_{p>L^C} 1/p^2 << L^-C. This justifies both changes by
Cauchy for C large.

## 2. Separate the prime, retaining the physical oscillation

Put Y=X/P, alpha=T z P/(X p). The outer phase becomes
 e(T z P/p), whereas the inner phases in (1) become
 e(-T z n/Y), common to all p. Each z lies in a fixed compact
interval J in the positive axis. As a function of p/P on [1,2],
expand the following in separate Fourier series on a fixed
larger period with smooth compact envelopes:
  * the smooth normalized outer shell weight, including W,
    the Jacobian and (p/(p-1))^2;
  * each a((p/P)n/Y), with fixed support in n/Y;
  * each smoothed w(p r) as a function of p/P, for fixed r.
In the last item gamma(b) is fixed, and the argument of the
interval is log(p r/b). Hence the coefficients and those of
each desired finite number of physical taper derivatives are
bounded by L^O_B(1) times (1+|index|)^(-2), by integration
by parts. Restrict r in advance to the enlarged range
  sqrt(X L)/(3P) <= r <= 3T^theta/P.
Each Fourier term has the following form, up to summable
coefficient bounds and polylogs:
 int_J sum_{m<=H} K_m(z) sum_{E rough} mu(E)
                   U_{m,E}(z) V_{m,E}(z) W0(z) dz,
where |W0|<=1, and
  K_m(z)=sum_{p~P} a_{p,m} e(T z P/p),
  U_{m,E}(z)=sum_{mE|r} lambda_r mu(r)/phi(r)
                 sum_n a0(n/Y)c_r(n)e(-T z n/Y).
Here |a_{p,m}|<=1 incorporates the m-dependent prime cuts,
the Mobius signs and any pure Fourier factors of p/P,
|lambda_r|<=1, and the normalized smooth a0 and its needed
fixed derivatives are bounded by log powers, with support
in [c/L^2,C2]. The second side V is of the same type.
Only m smooth and E rough in the original alphabets occur.
All restrictions on r are independent of p at this step.

## 3. Two vector bounds and an exact high moment

Set U(z)=(sum_{m,E}|U_{m,E}(z)|^2)^(.5). Then
   ||U||_2 << sqrt(Y) L^O(1),
   ||U||_infty << sqrt(Y) L^O(1) H^(.5) T^(theta-.5).            (2)
The first is precisely VHW at length Y, with G norm squared
bounded by O(L/phi(mE)) per component. Sum the norms squared.
Additive Mellin tails are negligible as above.

For the second, fix m and use the triangle inequality in l2(E)
BEFORE opening any pointwise estimate. Each r is charged at most
tau(b)<=2^(1/kappa) times in this squared indicator norm over E.
Discard m|r in the resulting positive majorant. In a doubled
r interval r~R, the distinct reduced fractions have separation
>>R^-2 on the circle. The finite transform of a0(n/Y) at beta
has modulus << L^O(1) min(Y,1/||beta||) by variation. Opening
c_r and summing the separated translates with 1/phi(r)<<L/R
gives O(L^O(1) (Y/R+R)), uniform even when the frequency wraps.
Since R>>sqrt(X L)/P and R<<T^theta/P, we have
   (Y/R+R)/sqrt(Y) << sqrt(P) + T^(theta-.5).
The first term is absorbed for large X since P<=H and
theta>.5 on any nonempty range. Sum over doubled intervals,
then pay sqrt H for m. This proves (2). Treat V identically.

Take k=floor(c log T/log(2P)) with 2 theta-1<c<1/2.
Uniformly for L^C<=P<=H this tends to infinity and k<P.
On expanding the 2k moment, equality of two k-term reciprocal
sums of primes implies equality of the multisets: clear the
product of the distinct primes and reduce modulo each, since
multiplicity differences have modulus <p. There are at most
k! (2P)^k such tuples. For any other tuple the reciprocal
difference has modulus at least (2P)^(-2k), so the phase
frequency is at least T P/(2P)^(2k) >= T^(1-2c).
Integrate against a fixed smooth nonnegative majorant of J;
arbitrarily many fixed integrations by parts beat the at most
(2P)^(2k) tuples. Consequently
       ||max_m |K_m| ||_(2k) << H^(1/(2k)) sqrt(k P).
The squarefree reciprocal argument requires no moment constants
depending uncontrollably on k.

Finally use Cauchy in m,E and Holder in z, with exponent 2k
on the maximum and 2/(1-1/(2k)) on both vector norms.
Interpolating (2), the total is bounded by
   X L^O_B(1) sqrt(k/P) H^(1/k) T^((theta-.5)/k).
Here H^(1/k)=P^o(1), and T^((theta-.5)/k)=P^((theta-.5)/c+o(1)).
The exponent (theta-.5)/c is strictly below 1/2. Since k<<L,
choose C large last to save any required log power including
all Fourier costs and the number of P bins. This proves the
claim, without any assertion that a signed submatrix can be
controlled by the unprojected positive energy.

