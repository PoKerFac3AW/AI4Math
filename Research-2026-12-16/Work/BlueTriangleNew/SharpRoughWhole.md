# Ordinary RH: all arithmetic blocks through sqrt(M)/J^(7/4) on small-h shells

This paper proof combines SharpDistinctAliases (especially sections
16-19), SharpJointDispersion, SharpArithmeticTranslate,
SharpPrimeModulusSieve and SharpRoughFour. The auxiliary GRH assumption
of SharpConditionalSeam is NOT used: only its deterministic mask,
spacing and freezing arguments are used. No claim of a Lean proof of
the analytic estimates is made.

Let L=log(2N), J=log(2L), H=N/M, and let A be the smaller doubled
prime scale in the actual ordered signed sharp reduction. Then the
entire union over all larger prime scales, all
 L^2 < H <= N^.005,       A <= sqrt(M)/J^(7/4),                    (1)
costs O(N L^2) in total. The union in the larger scale is essential.
This does not cover A above the indicated endpoint or all larger H.

## 1. Only the critical strip is new

Use SharpDistinctAliases section 17 for A<=sqrt(M)/L^C with C
a sufficiently large fixed constant. For the intervening whole boxes
we have a=log_N A=(1-h)/2+o(1), h=log_N H in [0,.005],
eta=2a+h-1=o(1), possibly negative. Replace the larger side by
Lambda as in section 16. The energy step through A<=sqrt(M)
follows by the spaced-packet argument in SharpConditionalSeam
section 1, based on ordinary RH only; the higher powers cost fits
by SharpVaughanBridge (5). All intersections among small boxes
cost O(N L^2) in aggregate since pq<=4N/H<N/J. This includes
the cross terms against the already removed smaller boxes.
Same-prime costs are paid by SharpVaughanBridge section 4.
Thus it is enough to estimate the mixed expression (34) on the
intervening A boxes:
 sum_p log p sum_t W(-t/H) sum_{n=N+t mod p}
   Lambda(n) w0(n/N) w0((N+t-n)/N).
All symbols have the conventions of SharpDistinctAliases; in
particular the second mask is genuinely N-dependent.

First freeze the second mask at w0(1-n/N) by an absolute error
O(H^2 L^3) per box as in SharpConditionalSeam section 2. Put
F(x)=w0(x)w0(1-x), with support inside [1/(2L^2),1].
Restrict n to integers without any prime below Y=N^.001. Since
n>=N/(2L^2), omitted Lambda values occur only on prime powers
of exponent >=2. For |t|<=H L^4, N+t-n>=N/(2L^2)-H L^4>0;
sum log p first over its prime divisors. The total error is
O(H sqrt(N) L^C1) per box for some fixed C1, negligible.
Truncation tails in t are harmless here and can always be restored
by Schwartz decay.

## 2. One exact rough expansion; no smoothness of rough sequences

Use the finite Heath-Brown expansion with Z=N^.01 of section 15b.
There are at most 220 factors: at most 110 Mobius factors supported
on d<=Z, at most 109 unrestricted factors and one logarithm.
The rough restriction on the PRODUCT n factors exactly into the
same restriction on every variable. It does not assert cancellation
or smoothness of any rough coefficient.

Use a smooth cutoff on each of the unrestricted or logarithmic
variables r, equal to 1 through A N^(-.009) and zero above
2 A N^(-.009), using a fixed Gevrey-2 profile. Partition into
the all-small option or the first large variable, using the
complementary cutoff there and no cutoff on subsequent variables.
The number of options is fixed. All estimates below are applied
to this same expansion. In the large option we explicitly remove
the rough condition on the chosen variable by an exact sieve
identity before any Poisson summation.

## 3. Large variable: stop the sieve in a dispersive range

Fix a large option at r and let U=N^.007. The elementary identity
for absence of prime factors below Y is
 1_rough(r)
  = sum_{d|r, d<U, Pmax(d)<Y} mu(d)
    + sum_{d|r, U<=d<UY, Pmax(d)<Y, d/Pmin(d)<U}
        mu(d) 1_{r/d has no prime factor below Pmin(d)}.          (2)
The first sum includes 1. Indeed expand ordinary inclusion-exclusion
and read each squarefree divisor's prime factors in decreasing
order. At the first crossing d>=U stop, and sum over subsets of
all smaller primes dividing r/d. The last selected prime may
divide r/d again; the strict inequality in the indicator is correct.

For the second sum d~D with b=log_N D in [.007,.008]+o(1).
Write r=d j. Separate the comparison Pmin(d)<=Pmin(j) by the
cyclic difference Fourier expansion with l1 cost O(L), using a
sentinel for j=1. Smooth masks on r, including its cutoff and
any log, separate in d,j with at most polylogarithmic losses on
doubled intervals: extend in the two normalized variables with
smooth cutoffs and use their absolutely converging Fourier series.
Any other coefficients are grouped with j into m with subpower
bounds by ordinary divisor estimates. There are only L^O(1)
choices of doubled intervals. We now have exactly the short
arithmetic product of SharpJointDispersion with n there equal
to the current d and X=N^(1-b+o(1)). The common F mask remains
untouched. We have
 b>max(h,eta),  14h+16b+14eta <= .198+o(1)<a.
Although that note states eta>=0, its proof applies here unchanged:
K=A^2/X=N^(b-h+eta+o(1)) still has positive power length,
H K/D^2=N^(eta-b+o(1)) saves a power, and for the amplifier in
the recovery argument choose tau fixed before N grows, so
z=b+h+eta+tau exceeds b+h by a fixed margin. All other inequalities
are strict. Freezing the mask earlier simply removes a t derivative.
Thus all stopped terms save a fixed power.

For the FIRST sum in (2), again set r=d j. The variable j is now
honestly free, with length S>=A N^(-.016) up to fixed factors.
Use a smooth Gevrey dyadic partition in j and ordinary doubled
choices for d and the other variables. To keep the Poisson step
uniform, separate the large-r cutoff and log(dj) by a Fourier series
in the normalized d coordinate ONLY, after smooth extension there.
Each resulting j-profile has Gevrey bounds of the same type
uniformly times (1+|mode|)^(-2), by integrating twice in d;
alternatively use the separated product of the d-only and j-only
log terms. The derivative bounds follow from the fixed cutoff at
dj/(A N^(-.009)): on its transition the scaled ratios are bounded.
The remaining coefficient on m, the product of all variables
except j, is N^o(1) on X=N^(1-s+o(1)), s=log_N S.
When p|m, sum first over p|N+t as in section 18. This saves
a power because h<a. For p not dividing m, Poisson in j has a
zero mode independent of t, killed by the full W sum. If S/A
exceeds L^10 the nonzero modes are negligible by Gevrey decay
(the transform arguments >=L^10 dominate the L^2 derivative
scale). Otherwise set u=max(0,a-s)<=.016+o(1), x=1-s.
Then x-a=h+u+o(1) and the test in SharpArithmeticTranslate gives
 28h+27u+5 max(x-a,0)+7 max(a-x,0)
 <= .140+.432+.105+o(1)<1.
When 1<S/A<=L^10 the convention u=0 merely absorbs polylogarithmic
factors into the permitted o(1). Thus all free terms save a power
as well. No other rough variable was completed in this step.

## 4. All small: three rough groups with a uniform packing margin

Cut each input into intervals of exponent width at most .00001
between 0 and 1, finitely many independent of N. Truncate each
upper endpoint also at its actual length from section 2. For a
nonempty block let x_i be the upper exponents. Their sum lies in
[1-o(1),1.0022+o(1)] since the full product lies between N/(2L^2)
and N. Each x_i<=.491+o(1). There are three disjoint groups
covering all factors, each with total exponent at least .015:
if at least two individual factors are that large, take two of
them and use the rest as the third group (weight >=.018-o(1)).
With only one large factor, take it and group the small factors
until reaching .015, with overshoot at most .015; the rest suffice.
With none, do that twice. Therefore every pair of groups has
combined exponent at most .9872+o(1), below 2a>=.995-o(1)
with a fixed margin. This includes both three equal thirds and
four equal quarters; the groups need not have equal lengths.

A group of remaining factors constructed above could exceed A.
For units we instead
use that EVERY INDIVIDUAL FACTOR is <A, so each group product
is prime to p. The four-factor argument only needs that unit
property, not the numerical size of a grouped product.

After extracting one L, group coefficients and coefficients of
any pair product are bounded by constants because every prime
factor is >=Y and all products are <=N^2, so the number of allowed
factorizations is bounded in terms of the fixed constants. Their
harmonic square masses are bounded by the rough harmonic estimate
in SharpRoughFour. The principal character costs O(N) per box,
as in that note, by the rough count and the frozen mask.

On nonprincipal characters let dmu assign (log p)/(p-1) per
character as in SharpRoughFour. For each Mellin frequency of F
let B_i denote the three group polynomials, with coefficients
normalized by r^(-1/2-it) at that frequency. SharpPrimeModulusSieve
(1) gives for every pair
 integral |B_i B_j|^2 dmu << A J,
using the length margin just proved. The shifted T has fourth
moment O(A H^2) by SharpRoughFour (3), since H^2 L^3<A.
Apply Holder to T and the three square roots |B_i B_j|^(1/2).
The product of these roots is the full absolute product of the three
polynomials. Including sqrt(N), the true Mellin mask cost O(J)
and the single logarithm L gives
 O(A sqrt(N H) L J^(7/4)).
Summing geometrically in A through (1) costs O(N L) per shell;
the principal costs fit by the O(L) boxes per shell. Summing H
gives the asserted O(N L^2). This is an aggregate signed result for
the stated region, not a bound for the complementary prime scales.

## 5. Optimized h range

The same argument gives (1) for every h<=1/65-rho with fixed rho>0.
Take gamma>0 sufficiently small compared to rho and below .0001.
In the critical strip a=(1-h)/2+o(1), use roughness cutoff N^gamma,
large-variable threshold A N^(-gamma), and U=N^(h+2 gamma).
Then the stopped exponent b lies from h+2 gamma to h+3 gamma
up to o(1), so 14h+16b+14eta<=30h+48 gamma+o(1)<a,
with both recovery margins fixed. Also b>max(h,eta).
For the main term the maximum loss in the free exponent is
u<=h+3 gamma+o(1). Its condition is
 28h+27u+5(h+u)+o(1)<=65h+96 gamma+o(1)<1.
This treats shifts as before even if h tends to zero.

For the all-small packing use exponent width gamma/2000 per
individual variable, so the total upper weight is at most
1+.11 gamma+o(1). The two largest inputs weigh at most
2a-2 gamma+o(1)=1-h-2 gamma+o(1). Thus with threshold
h+gamma, two individually large inputs leave at least h+2 gamma
up to negligible losses. With fewer, the greedy procedure leaves
ample room since a<=.5+o(1), h+gamma<.016 and every small-group
overshoot is at most h+gamma. Each pair now has total exponent at
most 1-h-.89 gamma+o(1), below 2a by a fixed margin. All rough
factor counts may depend on gamma, which is fixed. This proves
the extended range without changing the logarithmic endpoint.

## 6. Remove J^(3/4) unconditionally in the sieve step

For every fixed margin in section 5 the group pair product inputs
are supported on integers with prime factors >=N^gamma, in particular
none <=A^(gamma/2). The length is <=A^(2-delta) with fixed delta>0.
Apply (R) of SharpRoughPrimeSieve in place of SharpPrimeModulusSieve:
multiplication by the measure weights O(L/A) gives O(A) for each
of the three squared pair norms. Thus the stated region extends to
 A<=sqrt(M)/J,  h<=1/65-rho.
No moving-support version is needed here. This is still an ordinary
RH result, with the separate J from Mellin inversion retained.

