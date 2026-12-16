# Rough-band recursion: all arithmetic blocks through h<1/5

This is a paper proof for the same sharp ordered union as in
SharpRoughWhole, under ordinary RH. No Dirichlet GRH is used.
For any fixed rho>0 the aggregate over
  L^2<H<=N^(1/5-rho),   A<=sqrt(M)/J,   M=N/H, L=log(2N), J=log(2L)
and all larger prime scales costs O_rho(N L^2). In particular this
concerns the entire mixed packet with the true Lambda coefficient,
not a sum containing only four free variables. It does NOT control
the complementary scales or prove the original sharp theorem.

## 1. Setup and arithmetic masks

Use section 1 of SharpRoughWhole, replacing the initial roughness
threshold there by N^gamma with fixed gamma chosen below. The same
proof works: in the new A range
 sqrt(M)/L^C<A<=sqrt(M)/J,   a=log_N A=(1-h)/2+o(1),
where h=log_N H. The term H^2 L^3 and the prime-power error
H sqrt(N) L^C1 are still power saving; disjoint packet energy
and the pair intersection estimates need only A<=sqrt(M).
We need the mixed expression (34), frozen to
 sum_{p~A} log p sum_t W(-t/H) sum_{n=N+t mod p} Lambda(n) F(n/N)
with F(x)=w0(x)w0(1-x) and no prime factor of n below N^gamma.
Use the finite HB identity of SharpRoughWhole section 2, with
at most 220 original variables. Those with Mobius coefficients,
supported through N^.01, retain their rough restriction forever.
Each other variable r, with coefficient 1 or log r, starts with
the same restriction. There is just one logarithm per term.

Choose a constant e>0 sufficiently small compared with rho, say
 e<min(.0001,rho/100), and gamma<e/100. Partition each original unrestricted or logarithmic variable by a fixed smooth Gevrey-2 partition of log r/log N on [0,1], extended slightly and with each support diameter <=e/10000. For Mobius variables ordinary sharp power
intervals suffice. There are a fixed number of choices independent
of N. In a nonempty block the sum of upper exponents is at most
1+.03e for sufficiently large N; the total actual exponent is
at least 1-o(1) from the support of F.

## 2. Descending sieve bands and the branch rule

Put Y_j=N^(gamma/2^j), j>=0, and stop the band sequence after
the first band with Y_(j+1)<=2. Write R_j(r) for the indicator
that r has no prime below Y_j. Then exactly
 R_j(r)=sum_{d|r, all primes of d in [Y_(j+1),Y_j)}
              mu(d) R_(j+1)(r/d).                                (1)
A prime below the lower threshold cannot be removed by d; for
the band itself this is inclusion-exclusion, even for powers.
At the end the remaining indicator is one. Apply (1) to every
currently unrestricted or log variable when a band is processed.
Call the extracted parts d_{i,j}; the original r_i is the product
of these parts and a remaining variable v_i. At each level the
original smooth mask and possible logarithm are STILL applied to
r_i, not to v_i alone.

Use upper exponent bounds for the current atoms: the fixed
Mobius variables, the v_i, and each individual extracted prime.
To keep these upper bounds independent of the final v_i values
we bin primes in each band by dividing its log interval into
a fixed number of equal parts, so that upper exponent / lower
exponent <=1+e/100. For v_i take the original upper exponent
minus the sum of LOWER exponents of its extracted prime atoms.
Corresponding lower bounds subtract the upper exponents. Ignore
empty configurations. Total upper weight stays <=1+.06e:
all extracted primes divide n, so their combined exponent is
at most 1, and enlargements from rounding are <=e/100.
The upper bounds on individual v_i thus differ from their true
exponents by less than .04e for sufficiently large N.
The original real cutoffs are not sharpened by these bookkeeping
bounds.

Check for packing initially. After each band check again ONLY
if its total number r_j of extracted prime atoms (counting different
original inputs separately) satisfies
        r_j gamma / 2^j >= e/(10(j+1)^2).                        (2)
This decision uses just the counts. A packing succeeds when
the two largest upper exponents x1>=x2 obey
        x1<a+e,     x2<a-3e.
Add zero atoms if needed. Group all atoms into three groups with
each weight >=h+e and retain this branch as a stopped branch.
Such a grouping exists: if two atoms each reach h+e, their
combined weight is <=2a-2e, leaving at least h+2e-o(1).
If only one does, take it and accumulate one group until h+e;
its weight is below 2(h+e), and the rest suffice because
1-a-e>3(h+e) for h<=1/5-rho. With no such atoms, two greedy
groups leave enough by 5(h+e)<1. Choose the packing deterministically
from the binned labels. Each pair of group lengths has exponent
at most 1-h-.94e, strictly below 2a with fixed margin.
Weights here are upper exponents; representation as positive
integers makes these legitimate product length bounds.

On a failed check continue unless the bands have ended.
We treat all branches never stopped by packing in section 5.

## 3. Separable coefficients, with costs uniform in depth

Here are details to avoid paying an unbounded divisor loss as
Y_j tends to 2. For a stopped branch after band j, let r_*=sum r_k
over bands k through j. For each original input and band write
the squarefree divisor d as the product of r ordered distinct
primes with coefficient (-1)^r/r!. Assign bins to these ordered
labels. This counts every d correctly. A condition of distinctness
across groups is made exact by coloring each prime independently
with one of the three group colors. Within a group impose the
required distinctness directly. For each original input and band
use its own coloring. Require the prime at a position in group i
to have color i and multiply by 3 per position. The expectation
is then 1 for distinct primes and 0 for any forbidden cross-group
coincidence. This is a finite decomposition; no conjectural
independence is used.

Distribute the factorial locally: if r=r1+r2+r3 positions of this
input-band lie in the three groups, use 1/r_i! in group i and
the outside scalar r1! r2! r3!/r!<=1. At fixed product n0 of
atoms in any two groups, and fixed assignment of the product
to the original input slots within those groups, each collection
of prime atoms of a given input in a given group is determined
up to ordering once its combined product is specified: the
bands are disjoint. The factorials cover those orderings.
Indeed one may first assign n0 to at most 3*220 slots for all
extracted products and at most 220 slots for the remaining v_i
and Mobius variables. Hence the absolute coefficient is bounded by
   C tau_880(n0) 3^(r_pair),
where tau_880 counts ordered factorizations and r_pair is the
number of extracted positions in the pair. The same prime can
occur in at most one band and once within each input and group,
so r_pair<=660 omega(n0), where omega counts DISTINCT prime factors.

On stopped branches only, impose the independent upper and lower bounds of section 2 on each v_i before separating the masks. These redundant support restrictions remain in every separated mode. Never add these hard cutoffs on a terminal Poisson branch.
To separate original masks, expand their fixed smooth profiles in
the exponent log r_i/log N on a fixed larger torus. Include the
one logarithm divided by log N inside its profile. The total Fourier
l1 cost is bounded independently of N, and the modes give only
unit twists in each atom.
The factor L is restored once. We never separate the original
masks this way in the terminal Poisson argument.

For every fixed B>1, the harmonic coefficient square mass of a
pair, with its ordinary n0^(-1/2) normalization understood, is
at most
 B^(-r_pair) exp(O_B(j+1)).                                       (3)
Indeed insert B^(r_pair) and dominate the Euler product by that
of tau_880(n0)^2 (9B)^(660 omega(n0))/n0 on integers whose
prime factors are >=Y_(j+1), truncated at N^2. Its local factor
is at most 1+C_B/p since for prime powers tau_880(p^v) is a
fixed polynomial in v. The sum of reciprocal primes is
O(j+1) by Mertens, also at the final band. This argument handles
large powers without an exponential weight on their multiplicity.
Initially there are no extracted primes and (3) means O(1).

## 4. Character estimate and summability of stopped branches

The principal and nonunit terms may be subtracted BEFORE splitting
into branches. On the full rough Lambda input the nonunits n=p^v
cost O(A L^2) by progression summation; the principal costs O(N)
since the full W sum vanishes, the excluded progression t=-N mod p
has absolute mass O(1), and the Lambda mass is O(N). All that
remains is the nonprincipal character expression, with characters
extended by zero on nonunits. Thus even a v_i divisible by p
causes no issue.

Apply section 4 of SharpRoughWhole to the three grouped polynomials
with dmu as there. The t fourth moment is O(A H^2) since
H^2 L^3<=A. For pair products of the proved length margin use
SharpRoughPrimeSieve section 7 when 2^(j+1)<=c J for a sufficiently
small fixed c. The rough threshold Y_(j+1) is stronger than
A^(gamma/(2*2^(j+1))); its normalized loss is then O(1).
At later levels use SharpPrimeModulusSieve with loss O(J) even
without any roughness. Write R_j^*=1 or J for these losses.
By (3) and Holder on the three pair roots, the absolute estimate
for one labeled branch is
 A sqrt(N H) L J * (R_j^*)^(3/4) B^(-r_*/2) exp(O_B(j+1)).
Here each extracted position occurs in exactly two pairs, and
the single J outside the sieve is the Mellin cost of the frozen
reflected mask F.

For fixed j,r_* the number of choices of counts is at most
2^(r_*+220(j+1)), by weak compositions, and prime-bin choices
cost C_e^(r_*). There is only one grouping and one sequence of
decisions per such label. Choose B large and fixed relative to
these constants. Summing labeled branches stopped at j is bounded
relative to A sqrt(N H) L J by
 (R_j^*)^(3/4) exp(O_B(j+1) - c_e 2^j/(j+1)^2),
using the trigger (2). This series is bounded uniformly in N:
on the late part J<=C 2^j, so its extra factor is absorbed.
The initial stop requires only a constant. In particular no
N^o(1) loss has been inserted into this logarithmic estimate.

## 5. Terminal branches

On the branches that never stopped, use the last failed check
(possibly the initial one). Any further reduction of an individual
remaining variable's upper exponent is bounded by
 sum_{k>=0} e/(10(k+1)^2)<.17e
because no subsequent band triggers a check. The large atoms at
that failed check cannot be Mobius variables or extracted primes:
their exponents are at most .01 and gamma, respectively.
At the end the remaining v_i are truly unrestricted since the
last roughness cutoff is <=2. Consequently we have either
 * one free variable of true exponent >=a+.7e, or
 * two different free variables with exponents >=a-4e each.
In the first case use its Poisson transform, in the second use
both. The decision and variable identities depend only on
the original interval labels and the extracted primes, not on
the values of the free variables inside their smooth masks.

Undo the labeled representation in section 3 on these branches.
The decisions can be made invariant under permutations of the
prime labels within each input-band by sorting bin labels before
any check. In fact only counts and combined exponent bounds are
needed. The bands are disjoint, so the final tuple of products
d_i of extracted primes uniquely determines each band's divisor.
At any fixed remaining cofactor m the number of factorizations
into all d_i, all unchosen free variables and the fixed number
of Mobius slots is N^o(1). This uses the ordinary divisor bound
with a FIXED number of slots, not with the number of bands.
All coefficients and log factors can be bounded by N^o(1) here.
Choose smooth doubled partitions of the one or two chosen free
variables, with lengths S_i. The original masks on d_i v_i and
the frozen profile have uniform Gevrey bounds on these normalized
intervals as in SharpDistinctAliases 15b. A derivative at the
shrinking reflected endpoint costs at most a fixed power of L
per order. The original support forces m product S_i comparable
to N up to log powers, in particular m<<N/(product S_i).
If (m,p)>1 the nonprincipal expression is zero.

For a nonprincipal character modulo p, Poisson in each selected
free variable has zero constant mode and only nonzero dual
frequencies of length <=A L^6/S_i up to rapid tails. The first
alternative is therefore negligible. In the second, for fixed
m,t and p not dividing m(N+t), the character combination over
two nonzero modes is
 (1/(p-1)) sum_{chi nonprincipal} tau(chi)^2 conjugate(chi(c))
for a nonzero c mod p. Indeed each S_i is at least a constant times N^(a-4e), so A L^6/S_i<p and only the absent zero mode could be a nonunit. As in SharpDistinctAliases section 21
this is a prime Kloosterman sum minus 1/(p-1), hence O(sqrt A)
by Weil. Terms with p|N+t vanish. After the prefactor S_1 S_2/p^2
and the two dual lengths, the cost per m,t,p is N^o(1) sqrt A.
If either dual interval is empty the rapid error alone remains.
Thus after all sums the exponent of N is at most
 1-2a+8e + h + 3a/2 + o(1)
   = 3/4 + 5h/4 + 8e + o(1) < 1
by the original choice of e. This proves a fixed power saving for
the entire terminal contribution.

Finally sum A sqrt(N H) L J geometrically up to sqrt(M)/J,
then over O(L) shells. The principal, diagonal, higher-power and
small-A estimates above all fit. This proves the stated union bound.


