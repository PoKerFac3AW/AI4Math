# Fourth major-arc norm: the 39/59 threshold for the upper sampled bands

Paper proof under ordinary RH. This strengthens MirrorUpperSampling
(MUS), with the notation there and the arithmetic inputs of
ActualPrimeMajorArcs (APA), ActualConductorAmplification (ACA).
No bound for the remaining lower band, or for an individual center,
is asserted. In MUS one may take
    39/59 < r < 1,    A=X^(r-1),     U>=X^b,    77/107<b<1,       (1)
independently, with constants depending on r,b. In particular the
RMS assertion and a logarithmic exceptional-set assertion for the FULL integer interval
[X/2,X] hold for r>39/59. The exceptional proportion here is
O((log L)^4/L^2), improving to power-saving if r>2/3. We use the preprint and classical density
theorems cited in ACA with the same exponents.

Choose fixed 1-b<theta0<30/107 and
  max(theta0,1-r) < theta < theta' < 20/59.
Let R0=X^theta0, R=X^theta, Q=X^theta'. Keep precisely MUS's
pointwise treatment of |alpha|>=L^(-2) and the noncentral core
arcs of denominator q<=R0, |h|=X|alpha-a/q|<=2R0/q. For the
complement of the larger major arcs q<=R, |h|<=2R/q, the
sampling proof of MUS applies with this theta. Only Vaughan's
complementary estimate of APA section 4 is needed: theta<2/5,
and the central exception X|alpha|<=2R is disjoint from the
sampled band X|alpha|>=X^r. Thus theta>1/3 is harmless here.
In what follows consider the extra major arcs outside the core,
restricted to A<=|alpha|<=1/L^2; reflection allows alpha>0.
The larger arcs are disjoint since 4 R^2<X. Throughout them
                 q(1+|h|) >= R0.                               (2)

## 1. A fourth-power vector estimate

Use the actual primitive transforms of APA. The explicit formula
there (before taking its norm) and the Gauss expansion give
   |P(a/q+h/X)| <= C X / sqrt(q(1+|h|)) * (q/phi(q)) v_q
                    + O(R L^C)
where, summing over primitive zeros with multiplicity,
  v_q=sum_{d|q} sqrt(d/q) f_d,
  f_d=1_{d=1}+sum_{rho, conductor d, |gamma|<=Q/d}
                     X^(beta-1) [1_{beta>.8}+L^C 1_{beta<=.8}].
Increasing C is harmless below. The Gauss replacement and untwisted
background are as in APA. Errors from the left line and trivial
zeros are pointwise log powers per character since theta<1/2,
so covered by the displayed additive error. The tail |gamma|>Q/d
has a power gap over 1+|h| and is negligible exactly as in APA.

To verify the extra decay on each retained zero, on x~D in the
normalized physical integral use the phase gamma log x - 2 pi h x.
The taper has bounded supremum and total variation, and
L^(-2)/C <=D<=2. If |gamma| is smaller than a sufficiently small
multiple of |h| D, first derivative gives a gain O(1/(|h|D)).
Otherwise second derivative gives O(1/sqrt(|h|D)), relative to
the trivial scale D^beta. Take the better of this and the trivial
bound. Summing the latter square-root estimate costs
O((1+|h|)^(-1/2)) uniformly for beta>.8, and at most L^C times
this for other zeros. The pole obeys the same good bound.

We claim
                      sum_{q<=R} v_q^4 << L.                    (3)
For the pole this is immediate from sum 1/q^2. Use the triangle
inequality in the fourth norm to separate beta strips.
Write N_d(sigma) as in ACA and for one strip let
           v'_q=sum_{d|q} sqrt(d/q) N_d(sigma).
For .8<=sigma<1, writing delta=1-sigma, we have
  sum_{q<=R} (v'_q)^2 <<_e L Q^((6+O(e))delta).
Indeed the sum over common multiples of d,d' costs at most
O(L) times gcd(d,d')/sqrt(dd'); apply ACA's sparse gcd spectral
bound with support <=Q^((4+e)delta) up to a constant, and the
fixed and all-modulus counts of ACA (3).

Crucially,
               max_{q<=R} v'_q <<_e Q^((2+e)delta).
Group the divisors by K<=q/d<2K with K doubled. The characters
in each group induce DISTINCT characters modulo q, by uniqueness
of the primitive inducer. Their critical-strip zeros are unchanged
under induction; the added Euler factors have real-part-zero
roots. Every height in the group is <=2KQ/q. Jutila (1.7),
https://journals.msp.org/mscand/article/download/1943/1942/1974
page 46, thus gives a cost
     <<_e K^(-1/2) (2KQ)^((2+e)delta).
Sum geometrically since delta<=.2 and e is small. Combining these
two estimates gives a fourth power <<_e L Q^((10+O(e))delta).
The 1/L-width strips from ACA therefore sum to O(L^(1/4)) in
fourth norm since 10 theta'<4. No Q^e loss independent of delta
has been inserted in this part.

For .5<sigma<=.8 we may pay Q^e. By Holder and summing multiples,
 sum_{q<=R} (v'_q)^4
   <<_e Q^e sum_{d<=R} N_d(sigma)^4 sum_{l<=R/d} 1/l^2
   <<_e Q^((3*7/3+24/5)delta+O(e))
by the divisor bound and ACA (4), i.e. the fixed-modulus estimate
of Chen-Gupta-Li and the Montgomery-Huxley hybrid bound. Since
3*7/3+24/5=59/5, and (59/5)theta'<4, the finite-width strips of
ACA (sufficiently small fixed width) save a power even including
all L^C costs. The lowest part beta<=.5+epsilon0 has instead
Q^(5+O(e)) X^(-2+4 epsilon0) times log powers by unit counts;
this also saves a power. This proves (3).

## 2. Sampling the extra arcs

The O(R L^C) additive error in the majorant is negligible in the
estimates below: its fourth power integrated against alpha^(-2)
costs at most O(R^4 L^C/A), much smaller than X^3; against
alpha^(-1) it costs O(R^4 L^C). For the main majorant, q/phi(q)
<< log L by Mertens. On the union E of extra arcs use alpha
comparable to a/q and d alpha=dh/X. Thus with p=1,2,
 int_E |P|^4 / alpha^p
   << X^3 (log L)^4 sum_{q<=R} v_q^4 q^(p-2)
          sum_{1<=a<=q} a^(-p)
          int_{q(1+|h|)>=R0} (1+|h|)^(-2) dh
      + the above additive error cost.
For p=2 the result is O(X^3 L (log L)^4). For p=1 use (2):
the integral is O(min(1,q/R0)), gaining the crucial factor
1/R0 against q^(-1). This gives O(X^3 L^2 (log L)^4/R0).

Apply the real sampling inequality of MUS on each doubled alpha
shell, with the integer rounding error again handled once after
summing all shells. Before rounding, Cauchy over O(L) shells
bounds the mean square for E by
  << L [ X^(-1) int_E |P|^4/alpha^2
                   + U^(-1) int_E |P|^4/alpha ]
  << X^2 L^2 (log L)^4 + X^3 L^3 (log L)^4/(U R0).
As U R0>=X^(b+theta0) this is comfortably O(X^2 L^4).
This gives the RMS assertion. To obtain the claimed power-saving
exception count, an additional observation is necessary: the first
term as displayed yields only logarithmic exceptional density.

## 3. Exceptional density

Markov gives O((log L)^4/L^2) exceptional proportion for threshold
X L^2, before the already-budgeted deterministic contributions.
If r>2/3 choose theta,theta'<1/3. Then ACA's deterministic
second-norm argument covers the part of the extra arcs from the
pole and beta>.8 alone, since its relevant condition is 6 theta'<2.
Here apply that argument to the induced Gauss expansion itself
(not the pointwise stationary-phase envelope), using the individual
zero-transform second norms as there. Denote this part by F_1
and the rest by F_2. Each has the separate fourth-norm estimates
of section 2; for F_2 both estimates save a fixed additional
power of X by section 1's lower-beta and additive-error estimates.
Hence in the sampled Plancherel step F_2^2 saves a power, and
2 F_1 F_2 does too by Cauchy with each weight alpha^(-p).
Round the ENTIRE E signal once as in MUS, before splitting, and
bound F_1^2 deterministically also at unrounded real centers.
Markov therefore gives power-saving exceptional proportion in
this case. For 39/59<r<=2/3 we do not infer such a power saving
from (3) alone.

