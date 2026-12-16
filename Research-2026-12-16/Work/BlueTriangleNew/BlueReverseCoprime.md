# Reverse from the coprime mirror, with a short common dilation

Paper theorem under RH. Put f=Lambda-1 and
  S_ab(Y)=sum_{a m+b n<=Y} f(m)f(n),   S=S_11.
All arguments may be real, with the exact integer floor implicit.
Define a *physical* coprime model
  G_ab(Y)=sum_{u,v>=1} A(u,v) S_{a u,b v}(Y),
  A(u,v)=1/zeta(2) prod_{p|uv,p not dividing gcd(u,v)} 1/(p+1)
                     prod_{p|gcd(u,v)} (-(p-1)/(p+1)).
This is the full arithmetic convolution underlying SharpMirrorSignedFold,
before cutting d,u,v there. It need not be equated to a separately
tapered spectral component at smaller error than that paper proves.

Write L=log(2X), H=exp(C L^(2/3) (log L)^(1/3)), C sufficiently large.
There exist explicit X-independent real coefficients B(a,b) such that

  S(X)=sum_{d<H} sum_{a,b<=L^200} B(a,b) G_ab(X/d)
                         + O(X (1+log L)^2),                       (1)
  sum |B(a,b)|/(ab)^.46 < infinity.

In particular a uniform bound for the physical G_ab(Y) of order
  Y/sqrt(ab) * L^(4/3)/(log L)^(1/3)
in this range would suffice for the desired single-center S(X).
A stronger permitted a,b loss is (ab)^.04. This is a sufficient
criterion, not a bound on G. The point is the reverse implication
with actual sharp endpoints and the small outer dilation cost:
the absolute mass of the retained common d is O(log H), not O(L).

## 1. Exact coefficients

Use formal local variables x,y multiplying the two coefficients
of the triangular inequality by p. Then
  A_p(x,y)=1-(p^-1-x)(p^-1-y)/((1-x)(1-y))
          =(1-p^-2)(1-r(x+y))/((1-x)(1-y)), r=p/(p+1).
These are precisely the displayed coefficients. Put
   C_p=A_p/(1-xy),  B_p=1/C_p.
The Euler products C and B define double Dirichlet convolution
coefficients, the constant terms taken as the convergent products.
For |x|,|y| weighted at p^(-.46), both have summable absolute norms
over all primes after removing the constant one. Indeed
  A_p=1-xy+O_abs(p^-1.38)
by expanding the geometric series, since 3*.46=1.38 and 1+.46>1.38.
Hence C_p=1+O_abs(p^-1.38) and similarly for its inverse at large p.
At every remaining prime 2r p^(-.46)<1: the left side decreases for
p>=2 and is <1 at 2. Thus B_p has finite absolute norm there too.
Consequently
  G_ab(Y)=sum_{k>=1} mu(k) sum_{u,v} C(u,v) S_{aku,bkv}(Y),
  sum_{a,b} B(a,b) G_ab(Y)=sum_{k>=1} mu(k) S(Y/k)=:M(Y).
These are identities of finite sums after the constants have
been collected. In particular S(X)=sum_{d>=1} M(X/d).

For integer u,v up to Y, the elementary RH bound
  |S_uv(Y)| << Y log^3(2Y)/sqrt(uv)
follows by weighted Parseval as in BlueSignedDilations section 3.
Indeed for the u input use length Z=Y/u and phase u alpha.
In the integral of the input square against 1/(1/Y+|alpha|),
change variable beta=u alpha. On |beta|<=1/2 the ordinary RH
window bound gives O(Z log^3(2Z)); the other periods cost
O(Z log(2Z) log(2u)) by Parseval. Take Cauchy with the v input.
Bounded lengths satisfy the same estimate trivially. Thus
|G_ab(Y)| << Y log^4(2Y)/sqrt(ab) by the C expansion. For d<H
the discarded a,b tail in (1) costs at most
  X L^4 (1+log H) L^(-200*.04) << X.
It remains to estimate sum_{d>=H} M(X/d).

## 2. Replacing the long outer sum by an integral

For each k split H<=d<=X/k into doubled intervals I of lower
scale D>=H (last one possibly truncated), Y=X/(kD). We claim
  sum_{d in I} S(X/(kd)) = int_I S(X/(kt)) dt + O(DY L^-6).       (2)
If Y<=L^40 this follows directly from total variation: changes
are bounded in sum by O(Y^2 log^2(2Y)), negligible since D>=H.

Otherwise use the exact Fourier integral of BlueSignedDilations
section 3 with lengths Y, t0=exp(-1/Y) and common polynomial P.
The difference of the two carriers, normalized by D, is bounded
by O(L^-12) uniformly on |alpha|<=1/2. Here are details with
R=X/(kt) and t ranging over I. For the unrounded carrier
exp(R/Y)e(beta R), if |beta|Y<=L^18 compare sum and integral
by variation, obtaining O((1+L^18)/D). For L^18<=|beta|Y<=
2Y L^36, bound the sum by Suzuki Lemma 3 and partial summation,
and the integral by one integration by parts, each O(L^-18)
after normalization. Indeed Q=|beta|YD, log Q=O(L), log D>=
C L^(2/3)(log L)^(1/3), and D/Q<=L^-18. As in the single-v
case of BlueSignedDilations, endpoints may be cut arbitrarily.

For the exact floor, multiply this carrier at beta=alpha by
the periodic function exp(-{R}/Y)e(-alpha {R}). Smooth it by
a probability bump of width L^-18. The set within L^-18 of
integers costs O(L^-18) in both normalized measures on R:
use the periodic majorant of BlueSignedDilations section 2,
whose nonzero modes j up to L^36 have Y|j|>=L^40, and bound
its Fourier tail by smoothness. Outside this set the pointwise
error is O(L^-18). The smoothed multiplier has sum of absolute
Fourier coefficients O(log L) below L^36 and tail O(L^-18)
by variation and smoothing. Apply the preceding comparison at
beta=j+alpha. This proves the asserted uniform discrepancy.
The absolute integral of |P|^2 against the geometric kernel is
O(Y L^3), proving (2). Summing the errors in (2) over the
O(L) intervals per k and over k costs O(X L^-4).

## 3. The remaining continuous main term

Set Z=X/H and I(R)=int_1^R S(y) dy/y^2, R>=1.
After substitution the continuous total is
   X sum_{k<=Z} mu(k)/k I(Z/k).
For all R>=r>=1 we have |I(R)-I(r)| << 1+log(R/r).
In fact with F(t)=sum_{n<=t}f(n), extending by zero,
  int_0^R S(y) dy = int_0^R F(t)F(R-t) dt << R^2
by Cauchy and the RH Cramer bound, and partial summation gives
the assertion. Subtract the constant I(Z) in the k sum:
its total contribution after division by X is O(1) by the
RH estimate sum_{k<=Z} mu(k)/k << Z^(-1/4) and I(Z)<<1+log Z.
For k<=L^20 use the difference estimate, paying O((1+log L)^2).
For larger k use partial summation on each doubled interval
of scale K, with sum_{k<=t} mu(k)<<t^.75 and the variation of
I(Z/k) bounded by O(L^3) there from |S(y)|<<y log^3(2y).
Including 1/k costs O(K^(-1/4) L^3) on that interval,
summably O(1). This finishes (1).

