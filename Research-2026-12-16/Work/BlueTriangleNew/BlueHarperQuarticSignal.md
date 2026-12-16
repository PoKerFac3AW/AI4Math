# Quartic edge: an exact unprojected reduction to one true two-prime signal

Paper reduction under ordinary RH, using SharpMirrorCubicSquare (SCS),
BlueHarperRoughSlots (BRS), BlueHarperRoughEndpoint (BRE) and their
dependencies. No new spectral conjecture is assumed for the reduction.
Use L=log(2X), X^.86<=T<=X, h=K L^(-1/4), with K>0 fixed,
  theta=4/7+h, b=1/7+3h, c=2/7-4h, z=100h.
For any interval I in [2,T^theta] put I+=I intersect (T^(4/7-h),T^theta].
Let P(I) be the true unprojected sum of Zq on I as in SCS and write
||.|| for the L2 norm in the smooth shell majorant phi(m/T) dm/T,
m=X alpha. Define P22 by restricting this SAME P(I) to
  q=x p p' in I+,   p,p' primes, T^c<p<p', 1<x<T^z squarefree.    (1)
For large X this is unique, x<=T^(theta-2c)=T^(9h); also
p'<T^(2/7+5h). Thus the x cut is redundant except for x>1.
No projection onto coprime pairs is made. In particular all smooth
common divisors persist, and the center and taper are unchanged.

We claim
                ||P(I) - 2 P22||^2 <<_K X L.                      (2)
Consequently a positive norm estimate O(X L) for the whole field
is equivalent, up to constants, to that for this single genuine
prime family. This is NOT an estimate of P22 itself, and for a
signed integral one cannot drop its cross with the error field
unless one controls that cross or the P22 norm. Conditional on
this norm bound uniformly in I, SCS and SharpMirrorEntireSquare
section 2 restore the original sharp mixed and large-large square
through T^theta at total cost O(X L^2), with both lcm conventions.

## 1. Exact outer split

Follow SCS section 1 with the current h. Below I+ use the same
lower vector. Above, mark primes up to T^(1/7-20h) and use the
large-mass vector at z. The prefix slack c-b>1/7-20h and
2b-c=10h, theta-2c=9h are sufficient. All SFC logarithmic losses
fit exp(-c1 h log T) and the smaller interpolation degree needed
here is admissible. In the remaining q=x B, x is the marked part,
x<T^z and all B-primes exceed T^(1/7-20h). Remove x=1 by VHW:
its harmonic mass is bounded by the fixed rough Euler product.

If B has a prime with exponent in [b,c], take the first such prime
in increasing order, and use the selected case of BRS section 1
as in SCS. Earlier primes are merely tested to be below b, with
a bounded number of factors. Since gm has exponent at most
2theta-1+O(epsilon)<b in the off-axis calculation, the chosen
prime is in i. Retain the tests on gm too; the merged ordering
of its fixed primes with the others is a finite list of interval
comparisons. The same rough large sieve pays the physical axis.

For the other B, its primes are either small (exponents between
1/7-20h and b) or big (above c). If B has at least three primes,
at least two are small, as two big plus one small exceed theta.
The two small primes each cost O(h) in reciprocal mass, and a third
costs O(h) by summing it last against the interval I+. Others cost
O(1). VHW pays this whole class since
                  (1+z L) h^3 <<_K 1.                            (3)
We are left with exactly:
  A: one prime p;
  B1: one small prime r and a big prime p of exponent 3/7+O(h);
  B2: two big primes, exactly (1).
There cannot be two small primes alone by the lower endpoint.

## 2. Passing to physical divisibility

On A, B1, B2 use mu(q)/phi_E(q) in place of b_q with the VHW
power error of SCS; phi_E denotes Euler's totient. For fixed x,
let t be the product of the displayed primes of B. The leading
physical coefficient of the field in each case is
  sum_x mu(x)c_x(n)/phi_E(x)
         sum_{t|n,xt in I+} a(x,t),                              (4)
where a is -1 on A and +1 on B1 and B2. Indeed each prime factor
s contributes (1-s 1_{s|n})/(s-1); the multipliers s/(s-1)
on the pure divisibility term can be set equal to 1 with power
saving by BRS (2) in the SCS version. All s exceed T^.13.

Here is an important change from the cubic argument. For A the
discarded constant component can no longer simply be charged by
the estimate (1+z L)h^2. Instead in ALL THREE families every term
missing a prime divisibility condition, expanded in Ramanujan
sums, is supported at reduced denominators v=x or v=x s
with v<=T^.46. Its coefficient is <<1/phi_E(v): indeed the
missing prime harmonic sum is bounded even over its entire fixed
rough alphabet, and the retained prime, if present, uses
s 1_{s|n}=1+c_s(n), with unique identification of x. Use
the physical polynomial with the original taper. The frequencies
have mutual separation >=T^(-.92), so the cutoff tails can be
dropped with power saving and distinct centers are disjoint.
At v>=2 at most O(v T/X) centers meet the positive shell, since
there are none if v T/X is smaller than a sufficiently small
constant. Each costs O(X) in squared integral in alpha before
normalization. Thus the cost in our norm is
  << X sum_{v<=T^.46} v/phi_E(v)^2 << X L.
This follows also for a negative reflected shell by symmetry.

The physical shift-zero axis of (4) is harmless: at n<=3X only
O(1) rough t divide n. For each t the additive large sieve on
the x fractions after n=t j costs O(X/t + T^(2z))=O(X/t),
since c_x(t j)=c_x(j). Sum against 1/phi_E(x) and then over t
using its bounded rough harmonic mass. The zero frequency axis
is bounded by the positive sigma_1 majorant in BRS: the Gram
cost is O((1+z L)h) for A and O((1+z L)h^2) for the others
by SCS (2), and (log L)^2 times either is O(L). These estimates
apply in particular to B2 without assuming its shell norm bound.

## 3. The new bookkeeping of rough HB atoms

On A replace the prime indicator by
  1_{Pmin(t)>T^U0} Lambda(t)/log t,  U0=.005.
On B1 keep r as an atom and make the same replacement on p=t/r
(including its original size range). The power errors are as in
SCS: genuine higher powers have power-small reciprocal mass, and
the fixed roughness makes the number of possible r bounded.
There is NO condition (r,p)=1 imposed on the resulting integer p;
on prime inputs this follows by size. Keep (x,t)=1, automatic.
Expand Lambda=mu*log by the same HB identity, with M=mu_{<=T^.01}
and the constant-one sequence 1, convolution unit delta:
  mu=M * sum_{j=0}^{60} (delta-M*1)^{*j}.
All slots of t are rough at U0. A slot is a single factor after
binomial expansion, including the log slot and r if present.
Units are separated; each nonunit has exponent >=U0. Use smooth
doubled bins. Below, small means exponent below b and big means
above c. One can classify by lower doubled lengths, assigning
any bin touching [b,c] to the DI subset, with a harmless
O(1/log T) change; the exact two-big boundary is addressed below.

Select any subset in [b,c] as in BRS. If no subset works,
all atoms are small or big. There are at most two big ones.
If there are two, their complement in t must be 1 as
theta-2c=9h<U0. Thus this case is possible only on A.
If the small atoms have total below b and there are not two big
ones, there is one genuine long free slot with short complement:
neither r nor an M slot can be the long slot. Apply BRE and
SCS sections 3-4. In B1 the original p exponent is 3/7+O(h),
so its big lower bound is automatic; its remaining size cut
is just xt in I+ at fixed x,r. The 1/log p factor is smooth
on its true doubled supports. No loss of smoothness on the
long slot results. The intermediate divisor prefix, Brun bands,
g allocation, kappa and fixed-gap two-free estimates are
unchanged (the short complement includes r when present).

Otherwise the small atoms cross b for the first time in any
chosen accumulation order. The crossing sum must exceed c, so
the last atom and the preceding product have exponents in
[c-b,b] up to doubling errors, hence 1/7+O(h). Their remaining
cofactor in t is >=T^.23. Thus there are THREE rough groups,
two with exponents 1/7+O(h), one constrained by xt in I+.
This whole discarded field has Gram cost O(1) by (3) and SCS
(2): each group has harmonic mass O(h), summing the last one
at fixed x and fixed preceding groups. All multiplicities are
bounded by absolute constants on U0-rough t. In particular no
independent sum of norms over all partition boxes is taken.

## 4. Exact coefficient on the two big atoms

For clarity extract the branch on A with exactly two nonunit
slots of exponents strictly >c BEFORE any doubled-bin selections.
The complementary two-nonunit branch carries a one-variable cut
on at least one slot. Near c that slot is selected for DI,
which accepts sharp interval tests; far from c each cutoff is
constant in its doubled bin. No moving cutoff at c is imposed
on a remaining long free slot (its exponent exceeds .41).
Equivalently, near c separate the tests by a disjoint first
assignment. Thus there is no endpoint convention in the
following exact identity.

Both nonunits must be free since c>.01. One is the log slot
(the log of 1 vanishes), the other is a constant-one slot.
All M slots are 1. For each ORDERED assignment t=a b' with the
log on b', the coefficient in the Mobius expansion is
    sum_{j=0}^{60} sum_{k=0}^j (-1)^k binom(j,k) k = -1:
only j=1 contributes, by differentiation at 1. Including the
minus on A, and the log denominator, this gives
     + sum_{a b'=t, a,b'>T^c both U0-rough} log(b')/log t.        (5)
If both a,b' are distinct primes this is exactly +1 per
UNORDERED pair. The equal case has power-small Gram cost by
the prime-square count. In particular (5) is not the whole
Mobius expansion at t=p p': the untouched single log slot has
coefficient -1 on that integer, but is part of the full long
smooth family estimated together, not separately on semiprimes.
The +1 from (5) and the original +1 on B2 are the only copies
retained here. They have identical x and xt cuts.

For the remaining terms of (5), split the composite atom into
its actual prime factors in increasing order, allowing equality.
There are at most a fixed number, since they exceed T^U0.
Its exponent lies in (c,2/7+5h]. Any factor with exponent above
c leaves less than U0 for another, impossible. If some subproduct
has exponent in [b,c], use the selected-case estimate with this
subproduct: the ordered prime lists, product cuts and first
selection can be imposed with finitely many comparisons and
Perron separation as in SFC. First select any individual prime in [b,c]; otherwise all
individual primes are below b, and one takes the first
prefix reaching b, retaining the prefix and preceding comparisons
and the original atom cut. If it overshoots c, this already
gives the two near-1/7 products by the same crossing argument,
so no general subset selection is needed. In that case (3)
pays the terms with the other big atom as the third rough group.
All such sharp cuts lie on terms with a selected product or on
the Gram errors; they never require free-slot smoothing.

For the selected fields here the physical axes also obey O(X L)
directly by the argument for (4), since the coefficients are
bounded, t is U0-rough, and the upper bound O((1+z L)h)
for the Gram applies. For the combined long and selected HB
fields one may instead subtract the Gram errors and the pure
two-big field inside the two axis norms of section 2. The
de-sieving errors need only the BRS general-weight version with
the extra L and L^-30 as in SCS; h is polynomial in L^-1.
The remaining nonzero-axis estimates of SCS apply unchanged,
with h log T now of order L^(3/4). Here an ordered prime split
uses the fixed number of factors and, after g allocation, only
fixed powers of divisor multiplicities averaged as in SFC.
All new indicators that involve parts on both sides of the
selected subset are comparisons of products; successive Perron
separation costs only fixed log powers. This proves (2) by
the triangle inequality over a fixed number of fields.

## 5. The single remaining energy in this route

One may equivalently use instead of P22 the tapered transform
of the explicit physical coefficient
  sum_{1<x<=T^(9h)} mu(x)c_x(n)/phi_E(x)
    sum_{T^c<p<p', x p p' in I+} 1_{p p'|n},                     (6)
with x squarefree. The difference costs O(X L) in squared norm
by section 2. Formula (6) has no hidden rough HB variable, cutoff
projection, or unknown coefficients. Its current Gram estimate is
O(X L (1+z L)h^2), exceeding the budget by O_K(L^(1/4)).
An O(X L) bound on (6) would finish this quartic enlargement;
it would not address all larger denominators in the triangle.

