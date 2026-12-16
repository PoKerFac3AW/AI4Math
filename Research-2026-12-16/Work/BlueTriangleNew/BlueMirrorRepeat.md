# A repeated-frequency saving in the first mixed cell

Paper theorem for the same integral and bins as MirrorMixedCube
and BlueMirrorAssembly. Write q=gu<=Q<q'=gv, g=(q,q'), use
g~G, u~U, v~V, a~Y, P=GUV/X, J=X/(GV)=U/P.
Here a is the first numerator, Y not the taper length.
Fix 0<delta<1/20. All dyadic boxes with

 P>=X^delta,   G U^3 <= X^(1-delta),
 P X^delta <= Y <= U X^(-delta)                            (1)

together cost O_delta(X^(1-eta)) for some eta>0. There is NO
lower bound on G, and no appeal to cancellation of the second
denominator coefficient. E.g. G~1,U~X^.30,V~X^.82,Y~X^.21.
This is a genuine first-cell range, not merely a reclassification
of later numerators. The two global cuts of MirrorAllLater are
automatic here: gu>=U>=X^(2 delta), a/(gu)<<X^(-delta).
No bound outside (1) is claimed.

## 1. Setup and the savings needed

Use the primitive opening and notation of MirrorBeyondProduct
sections 1-2 with the precise continuous changes of MirrorBeyondTaper.
Both q<=Q and q'>Q are allowed: GV>=X^(1+delta)/U>>Q, and
the cutoff gu<=Q is a one-variable interval at fixed g. On (1)
u>1, so no k=0 term on opening the second primitive numerator.
Keep the truncation f<<P L^3 BEFORE dropping (u,v)=1.
We give the parameters to avoid ambiguity:
 g=sc, v=f d w, u=d h z, ell=h y, (y,z)=1, (a,gu)=1.
Here d is the inclusion divisor enforcing (u,v/f)=1; h is
the gcd of u/d and ell. For fixed g,s|g,f,d,h, the ranges are
 Z=U/(dh), z~Z; a~Y; 1<=y<=B=C s f J/h; w~V/(fd)
(up to harmless absolute factors, with C fixed). Write Fw=V/(fd).
Keep all the actual bin restrictions. The two phases are

 e(Xa/(g d h z)) e(-a y w/(s z)).                         (2)

The outside factor is O(X^o(1)/(Y s f)); m_1,m_2 from the
logarithms cost harmonic sums. The coefficients include mu(u),
mu(f d w), squarefree and coprimality tests as in that proof.
At fixed g,f,d,h, all w-only arithmetic is independent of a,y,z;
the z-only arithmetic can be left outside the sum over a,y.
The mixed weight chi(c d w h y)exp(-c d w h y/X)e(-t c d w h y/X),
t=X(alpha-a/q), |t|<<L^3, can be removed by two Abel summations
in w and y, leaving separate interval cuts. This costs L^O(1)
by the log-coordinate variation proof of MirrorBeyondTaper and
MirrorBeyondProduct section 3. The logs depend on z or w alone;
W enters with |W|/q<<1/Y and smooth variation in z at fixed a.
If summing first over d or h, one can instead remove the smooth
weights in d or h and w by the same argument, keeping y fixed;
the endpoint of the inner d or h sum can be common across w.
More precisely when y also varies, first remove dependence on w
by a single Abel integral; the remaining derivative of the mixed
weight has polylog sup (in log w) and variation in d or h for
each y by the same derivative-variation bound, uniformly on its
support. The u and v cutoffs are dealt with below.

The usual Cauchy and additive large sieve from (5) there charge,
at fixed g,s,f,d,h, in units X/G=V J, a bound X^o(1) times
 sqrt{ P/(Y s f^3 d^3 h^2) * (1+Y f d/P)
                            * (1+s f U^2/(V d h^2)) }.       (3)
The part with s f U^2/(V d h^2) instead of 1 sums over f,d,h
to O(X^o(1) U sqrt(P/V)), which saves at least X^(delta/2)
apart from subpower factors by (1). The part with 1 sums to
O(X^o(1)/sqrt(s)). Thus it suffices to save any fixed power
in the coefficient norm of the large sieve for s<X^sigma,
where sigma=delta/20. We divide into large d, large h and the
remaining range. Summing over s|g and averaging over g~G costs
only X^o(1) after this normalization.

## 2. Elementary reciprocal cancellation, including Mobius weights

For fixed beta>0, x~H, X^beta<=H<=X^C, X^beta<=|A|/H<=X^C,
the interval sums of e(A/x) save a fixed power of X relative
to H, uniformly on subintervals. This also holds with weight
mu(x) or mu(x)^2, in either case allowing (x,D0)=1 for a
nonzero integer D0 of size at most X^C. Constants and powers
can depend on beta,C, not on the interval.

Here are details. Put F=|A|/H, E=min(F^.5,H^.5), and take an
integer r>4C/beta. Difference r times with shifts <=R=floor(
H (E/F)^(1/r)). Then R is at least a fixed power of X and is
o(H). The ordinary iterated shift inequality (as at the end of
BlueMirrorG) bounds the normalized sum to power 2^r by
 O_r(1/R + average of absolute normalized r-fold differences).
The phase of a difference with shifts n_1,...,n_r has second
derivative comparable to F n_1...n_r/H^(2+r) by integration
of the derivative of order r+2, of constant sign. Thus the
second derivative test averaged over the shifts costs
 O_r(sqrt(E)/H + 1/sqrt(E)), proving the first claim.
The squarefree case follows by opening sum_{l^2|x} mu(l)
and the coprimality by divisors t|D0. For lcm(l^2,t)<=H^.5
apply the preceding argument on the progression; for larger
lcm the total is O(X^o(1) H^.75), since a contributing modulus
is O(H) and sum_l min(H^.5, H/l^2)<<H^.75.

For mu with no coprimality use, under Dirichlet convolution,
 mu=2 mu_small - mu_small*mu_small*1 + mu_big*mu_big*1,
cutting at H^.2. The middle term uses the unweighted bound
on lengths >>H^.6 with a harmonic cost. In the last term group
the last two factors, with coefficients bounded by the divisor
function. On dyadic boxes m~M, n~N, both lengths >>H^.2,
apply Cauchy in m and expand in n,n'. The terms
 |n-n'|<=N X^(-beta/20)
are a power-smaller proportion. Otherwise the reciprocal phase
in m has scale comparable to F |n-n'|/N, hence retains a power,
and the interval restrictions on mn,mn' leave an interval.
This proves the mu estimate. Finally exclude primes dividing D0
by convolution with the indicator of integers b supported on
those primes. For b<=sqrt(H) the sums still save a power;
the tail costs O(H^.875 X^o(1)) by
 sum_{b>sqrt H,supported} 1/b <= H^(-1/8)
             prod_{p|D0}(1-p^(-3/4))^(-1) <= H^(-1/8) X^o(1).
The last product bound follows by ordering the O(log X) factors
and using that the j-th prime exceeds j. This proves the lemma.

## 3. Large h and large d

If h>=X^sigma, group h dyadically at H, keeping d fixed. With
z,a,y fixed the second phase of (2) does not involve h, whereas
the first has scale X a/(g U)>>sqrt(X/L). The h arithmetic is
mu(h) times exclusions against d z, g, f, m_1 and a. Indeed
mu(u)=mu(d z)mu(h) when (h,d z)=1; the gcd defining h has
already become (y,z)=1. There is no h,w arithmetic test:
(u,v/f)=1 has been expanded and (u,f)=1 is retained. All
size conditions on h are intervals at fixed z,a,y. Use section 2
and the variation statement of section 1. The resulting coefficient
per z,a,y is bounded by H X^(-eta) apart from subpowers, with
w now separated. In (3) one may replace h by H and multiply by
this improved bound instead of summing trivially over H indices:
the z,y ranges are comparable, the multiplicity argument uses
only those ranges and the sieve uses the same distinct frequencies.
This saves a power in the entire grouped estimate.

For d>=X^sigma and small h group d~D0, now with h fixed. The
d arithmetic is mu(d)^3=mu(d) with exclusions against h z, f, g,
m_1,m_2,a,w, by the two Mobius factors and the inclusion mu(d). Any zero factors outside
this sum can be retained or dropped after estimation. The sole
joint arithmetic condition is (d,w)=1; expand by b|d,w.
For b<=sqrt(D0), d=b n now has weight mu(b)mu(n) with exclusions
also against b (zero unless b squarefree). Section 2 saves a
power over D0/b. For larger b retain O(D0/b). In the large sieve
the w coefficient norm gains b^(-1/2) since b|w; only b<<V/(fD0)
can contribute. Consequently summing b costs at most
 O(D0 X^(-eta) + D0^.75)
after reducing eta if necessary. There is a joint dyadic size
cut V<=f d w<2V.
To handle this sharp cutoff, replace it with a smooth mask
at relative thickness X^(-kappa), with kappa positive and much
smaller than all preceding power savings (choose it last).
Now the w derivative and d variation argument in section 1
loses at most O(X^(2 kappa)), harmless. The error is treated
BEFORE grouping d, at each fixed d with the original (3):
the w support by the edge is of length O(X^(-kappa) Fw+1),
giving a square-root gain in the coefficient norm, without
changing the sieve spacing or length term. Indeed
 Fw=V/(fd) >> V/(P L^3 U)=X/(G U^2 L^3)>>X^delta/L^3.
Use variation O(1) for the edge mask in w alone. This proves
the requisite saving for either large-index case. When grouping
variables throughout, all widened dyadic ranges can be taken
within fixed factors of the stated scales; univariate cuts
are always retained before the reciprocal test.

## 4. Repeated frequencies in the small-index range

Now d,h,s<=X^sigma. After the two Abel summations of section 1,
form the coefficient at each reduced frequency class by summing
over a and y BEFORE Cauchy. Distinct z are determined by reducing
s times the frequency, since (a y,z)=1. For fixed z we group
by a y modulo s z. The coefficient depending only on z has
modulus X^o(1) and may be discarded after absolute squaring.
The residual a,z weight has polylog sup and variation in z,
except the test (a,z)=1. The y restriction is a common interval
in [1,B]; (y,z)=1 is retained. In particular the total squared
coefficient norm, without the scalar 1/(Y s f), is at most
X^o(1) times the sum over z~Z of
 sum_{r mod s z} |sum_{a,y: a y=r mod s z}
      1_{(ay,z)=1} A(a,z) e(Xa/(g d h z))|^2.             (4)
Here A incorporates (a,gdh)=1, all other a-only conditions,
and the described smooth and interval weights. The old bound
was O(X^o(1) Z Y B (1+Y f d/P)). We save a fixed power from it.

For identical a, (a,sz)=1 implies y=y' mod s z. Thus all these
terms cost O(X^o(1) Z Y B (1+f d/P)), saving by (1).
For different a,a' write
 a y-a' y'=j s z,   |j|<=C' Y f d/P=:T.
Here T>>X^delta. The terms j=0 cost O(X^o(1) Z Y B) since
the product a y has only X^o(1) factorizations. For fixed
a,a',y,j!=0, solve for z in one progression of modulus
 M=a'/gcd(a',j s),  y'=(a y-j s z)/a'.
If insoluble there is nothing to estimate. The y' interval
restricts z to an interval; the coprimality tests remaining
are precisely (z,a a' y)=1, since then y' is also a unit
modulo z. In particular the progression is reduced modulo M
or has no eligible terms. Note M<=2Y and
 Z/M >> X^(delta-2 sigma).
Expand (z,a a' y)=1 by divisors b, necessarily coprime to M.
Those with b>X^sigma contribute trivially at most
 X^o(1) (Z/(M X^sigma)+1).
For b<=X^sigma we have a progression of step M b. The phase
 X(a-a')/(g d h z)
has scale at least X/(g U)>>sqrt(X/L), and spacing-adjusted
length Z/(Mb) saves a positive power over 1. The unweighted
reciprocal argument of section 2 applies unchanged with a
real shift in the denominator: on writing z=M b(n+theta)
the derivatives have the same estimates. Partial summation
handles A(a,z) times the conjugate of A(a',z).
Hence the cost at fixed a,a',y,j is O(X^(-eta) Z/M).

Finally, for each j!=0,
 sum_{a'~Y} gcd(a',j s)/a' << tau(|j|s) << X^o(1)
by counting multiples of each divisor. Summing the last bound
over a,a',y,j therefore gives O(X^(-eta+o(1)) Z Y B T).
This proves a power saving in (4). Cauchy and the ordinary
additive large sieve on the distinct frequencies (spacing
at least a constant times 1/(s Z^2)) now give the claimed
saving in (3), including the true repetitions. The normalizations
and dyadic summations in section 1 complete the proof.

This method specifically uses reflection. For the conjugated
positive-energy problem the carrier in the last progression
could vanish and the proof would fail.
