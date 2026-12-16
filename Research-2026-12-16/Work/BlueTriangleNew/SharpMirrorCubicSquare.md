# Cubic-width extension of the full mirror square

Paper theorem under ordinary RH. Take SharpMirrorEntireSquare
(SES) with exactly the same W,K,b_q,Z_q,T,X, original mixed
and large-large terms, and ANY fixed K0>0, but replace B(T) by
       B(T)=T^(4/7+K0 L^(-1/3)),       L=log(2X), J=log L.
The same O_{K0}(X L^2) bound holds for ALL the terms removed
there with this enlarged cutoff, with all gcds, independently
sharp endpoints, and the same shell summability. In particular
this pays the full growing upper band of order L^(2/3) doubled
intervals in one estimate, not their individual norms.

The new ingredients beyond SES are BlueHarperRoughSlots (BRS)
and BlueHarperRoughEndpoint (BRE) combined with the logarithmic
dispersion proof in SharpMirrorFullCluster (SFC). We specify
the transfers because simply adding BRS estimates for many
doubled intervals would not suffice. We only use projection 1.

## 1. Positive decomposition on one shell

As in SES reduce to its positive (2) for every sharp interval
I in [2,B(T)], T>=X^.86. Put
 h=(1+K0)L^(-1/3), theta=4/7+h, z=100 h,
 b=2theta-1+h, c=2-3theta-h.
Below T^(4/7-h) the unmasked proof of SES applies with
rho=h (thus b,c in that proof are its lower-side values).
On the remaining upper interval I+ use the marking threshold
T^(1/7-20h) and the Y(q)>=T^z estimate in BRS section 1,
but with the following uniform choices. Use SFC sections 2-4,
not a worst case T^o(1): the effective deficit is
f=theta-log_T A on a doubled i slot, at least log_T(gm)
up to O(1/log T), and likewise for j. Here g is always the
internal gcd, unrelated to the original pair restriction.
The inequalities 2b-c,theta-2c<=10h and the prefix overshoot
bound leave margins >>h. Smooth truncation uses epsilon=c0 h
for a sufficiently small fixed c0. The two axes are controlled
as in SES, since on the complement the large part of q is
>=T^(4/7-h-z)>T^.5. These are whole-interval estimates.

On the complement write q=x B with x=Y(q)<T^z and all primes
in B exceeding T^(1/7-20h). Suppose B has at least two primes.
Discard the portion with a prime of exponent within 30h of
1/7 or 2/7. Its VHW H0 cost (VHW=VaughanHarperWindows) is
          << (1+z L) (h+1/L)^2 <<_{K0} 1.                      (1)
Indeed at fixed x the marked narrow prime and one other prime
each cost O(h+1/L) in reciprocal-phi mass, the latter after
fixing all other factors, by Chebyshev and the width of I+.
All additional rough factors have bounded reciprocal mass.
For the rest the least B-prime lies in [b,c] in exponent:
all exceed b and two above 2/7+30h exceed the upper limit.
Apply the selected-slot proof in BRS section 1. In detail
gm<=T^(2theta-1+O(epsilon)), so the selected prime belongs
to i. The product x of all marked primes is kept as one
coefficient, and the ordered other primes give at most a
fixed divisor power per product. The comparisons and actual
endpoints separate by half-integer Perron. Use SFC section 4
to average all divisor powers. Both axes cost O(X L) by
the same rough physical large sieve and the unrestricted
sigma_1 bound as in SES. No condition on pairs of distinct
pieces is imposed: their norms will be added.

## 2. Single prime and the doubled-interval pitfall

Only q=x p in I+ with p the unique unmarked prime remains.
For x=1, VHW costs H0<<h+1/L. For x>1 follow BRS (1) with
d=1. The replacement b_q by mu(q)/phi(q) costs a power saving
by RH as there, since q<=T^.58. The -1 component of c_p has
H0-type Gram cost
           << (1+z L)(h+1/L)^2 <<_{K0} 1
by summing 1/(p-1) for fixed x first. The p/(p-1) error is
power saving by the estimate below, as p>T^.5. Up to a common
sign the remaining physical coefficients are
 C(n)=sum_{1<x<T^z} mu(x)c_x(n)/phi(x)
             sum_{t|n,(x,t)=1,xt in I+} a(x,t),
initially a(x,t)=1_{t prime}.

Use the Gram quantity G of BRS section 2 (there denoted J),
with d=1. The coefficients at v=x r are obtained by summing
a(x,t)/t for multiples t of r as in that section; x>1 and
(x,t)=1 keep the pole absent even for nonsquarefree t. When
t is rough at the FIXED cutoff U0=.005 in BRE, x is uniquely
determined by v and
  sum_{r|t, t rough, xt in I+} 1/t << 1/r
even across the whole interval: here r is fixed and the sum
is over t, and t/r is also U0-rough, with bounded reciprocal
mass by the Euler product. Thus Cauchy proves
 G << sum_x 1/phi(x) sum_{xt in I+} tau(t) |a(x,t)|^2/t            (2)
without a factor counting doubled intervals. In this formula
and below x is restricted to squarefree integers >1 and <T^z.

For general t use the band probabilities of BRS section 2 with
u=1/J and band weights (j+1)^(-2). In that case allow an EXTRA
factor O(L) on the right of (2), from the unrestricted harmonic
sum over multiples of r, as well as M(x) and N(t) there.
One has sum_x M(x)/phi(x)<<1+z L as in BRS by expansion.
This second version is used only on errors with many log
powers of saving. The general Gram, VHW and physical-axis
argument of BRS section 2 remains valid: coefficients at v
are at most X^o(1)/v even paying the extra logarithm. For
the original prime field the physical diagonal is bounded by
the rough large sieve in SES with P=p. Its frequency axis
cost is O(X L) also directly from (2), since
G<<(1+z L)(h+1/L) and sigma_1(v)/phi(v)<<J^2. Thus removing
terms of G<<1 leaves both axes controlled by triangle in the
physical and weighted coefficient norms. No upper bound on
a Hermitian submatrix is inferred by deletion.

## 3. Fixed first roughness and quantitative de-sieving

Use the initial expansion of BRE: replace prime by
1_{Pmin(t)>T^U0} Lambda(t)/log t, and expand by the short
Mobius identity, with that same roughness on all slots. Prime
powers have power-saving cost in (2) since t>T^.5. In the
classification of BRS section 3 every exceptional tuple has
a divisor s near 1/7 or 2/7 (within 20h in exponent), and
t/s>=T^.23. The argument uses only the upper bound T^theta
and the lower bound t>=T^(4/7-h-z); the sole long slot when
needed has exponent at least 4/7-h-z-b-o(1)>.41 eventually.
On U0-rough integers of size <=3X every fixed divisor power is
bounded by an absolute constant, because Omega is bounded.
The reciprocal mass for s is O(h+1/L), by extracting one
large prime and summing it last. At fixed x,s the same bound
holds for t/s since xt lies in I+. Thus (2) for the entire
exceptional coefficient costs O((1+z L)(h+1/L)^2)=O(1).
This is the cubic budget responsible for the endpoint.

Now apply BRE's intermediate expansion on a long slot, from
U0 down to u=1/J, with its same increasing prefix rule.
Only in the remaining long case open the Brun bands as in
BRS section 4 with even truncation levels rounded up from
       C1 (J/log J + (j+1)^6).
The combined divisor exponent is O(1/log J)=o(1). This loss
is allowed ONLY on the fixed-gap long branch. The error
argument of BRS (3) now gives on each doubled t interval
of size >T^.5
 sum_bad tau(t)^B N(t)/t << L^-30 / L
for any required fixed B and sufficiently large C1. Indeed
the factorial tails for occupied bands after stripping one
prime power are <=L^-50 exp(-j), the u-rough Euler mass
is J^O_B(1), and the extraction penalty is O_B(J^2).
Summing even O(L) doubled intervals and paying the extra
L and the x mass in the general version of (2) still gives
G<<1. This justifies treating the retained coefficient by
its two axes and the remaining signed off-axis sums.

## 4. Multiplicity and sharp endpoints on the retained field

Use BRS section 5 with its fixed-g allocation after choosing
all products, and no d condition. In the selected case the
subset exponent after division lies between b-f-O(1/log T)
and c+O(1/log T), where f=theta-log_T A is the effective
deficit. Indeed the removed part divides g and g m i=x t
is at most T^theta. The selected variable stays rough at
least at u>z. For the factor arising from BRE's intermediate
prefix, impose only the prescribed prime ordering within its
squarefree divisor. No coprimality between the intermediate
divisor and the remaining part of the long slot is inserted.
All doubled lengths and log weights on the old products
remain separable; 1/log t on its true support can be treated
by bounded-variation partial summation with Mellin/Perron
separation in the selected case.

Here the uniformity needed is stronger than exp(O(L/J)).
At fixed g,m with x=m r and physical divisor r t=g i, the
factor r/phi(x) is at most O(J)/m. The number of allocations
of g among the fixed list of slots is bounded by a fixed power
of tau(g), paid in the outer harmonic sum. The Brun product
is a sum over squarefree divisors with modulus-one or zero
coefficients: the bands have disjoint prime alphabets, so
there is no factor counting independent assignments to bands.
At fixed j' on the opposite, unselected, side the number of
tuples over the product g j' is bounded by a fixed power of
tau(g)tau(j') by the same argument. For a selected pair v,w,
once g is allocated, each reduced product has multiplicity
at most a fixed divisor power as in SFC section 4. The smooth,
ordered-prime, and size cuts cost fixed log powers or the
usual X^O(epsilon) by separation, including the test xt in
I+. Consequently the logarithmic-loss dispersion estimate
of SFC applies, with saving exp(-c h log T) times log powers.

If both sides are long, use the last-slot allocation and lcm
extraction of BRS section 5. Here subpower divisor losses are
harmless. Both extracted short complements have exponent at
most b+z+o(1)=1/7+o(1), and the long lengths exceed T^.26.
All physical product lengths on nonempty frequency pairs
have exponents between .42 and .574. The genuine long-slot
proof in SharpMirrorSinglePrime therefore has fixed slack,
including the sharp I+ endpoints since
 3theta/2+b+z-1+o(1)=o(1)
is absorbed by fixed smoothing kappa. The extra 1/log t
has uniform scaled derivatives on the relevant ranges; no
high Perron twist is used on the smooth long variables.

This proves the unprojected O(X L) squared norm on every I
at once by a fixed number of norm additions. Apply SES section 2
unchanged, including the bounded shell multiplicity in its
shallow mixed case. This proves the assertion. It is neither
a fixed-power advance beyond 4/7 nor a Lean certificate for
the remaining triangle.

