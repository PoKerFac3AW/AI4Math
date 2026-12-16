# Thin multiplicative energy with weak and strong slots

Paper lemma for the five-slot transition in SharpThreeBin. Fix a
bounded number of slots, L=log N and 1/L<=delta<=gamma, gamma>0
fixed and small. In a single moment bucket let there be r weak
slots and s strong slots, repeats allowed. Their coefficients are
normalized with 1/sqrt(n). Each of these r+s slots has support
 n>=N^c, n<=N^C, exponent log n/L in an interval of width O(delta)
with fixed c>0,C. Additional fixed-strength spectator slots may lack
both narrowness and the lower bound. Allow all coefficients to be
complex. We require just the following majorants, permitting a
separate scalar on each slot:
               prod_{p|n, p<=N^b} min(2,V log p/(b L)),             (1)
where b is comparable to delta on weak slots and bounded below
by a fixed positive constant on strong slots and spectators,
1<=V. Fixed constant multiples per SMALL prime may be allowed.
Above N^b the local bound must be ONE, not 2 per prime. Ordinary
rough indicators obey this majorant; so do the smooth shallow
Mobius cutoffs in section 3 after Fourier decomposition.

The squared coefficient mass of the Dirichlet product is
        << poly(V) delta^(s-max(0,r-1)^2)     if r>=1,             (2)
and <<poly(V) delta^s if r=0. In particular r=3,s=1 costs
delta^(-3); r=1,s=2 gains delta^2 and r=0,s=3 gains delta^3.
Their product is delta^2. With two weak slots each repeated twice
and three strong slots each repeated twice this accounting is
exact (3+1+0=4 weak, 1+2+3=6 strong). The square roots in the
three-bucket Holder step therefore give a gain delta^(1/2).
For r=2,s=2 the cost is delta, and for r=1,s=2 it is delta^2.
The lemma is uniform in translations of the exponent intervals.
All constants may depend on fixed slot counts and fixed margins.

## 1. Local bounds for a factor matrix

Expanding the squared coefficient norm gives pairs of tuples
with equal product, counted with weight 1/product. Every such pair
has at least one matrix of positive integers u_ij with these row
and column products, by distributing each prime exponent between
the two lists. For an upper bound use all matrices. The weights
become prod 1/u_ij. Choose thresholds B0=c0 delta and B1=c1 with
fixed c0,c1>0 small, B0<=B1, below all respective b values. Call
the r by r weak-row/weak-column cells weak; other cells are strong.
For each prime occurring:
 * for p<=N^B0 the total extra weight is at most
     C0 min(1,V log p/(delta L));
 * if p<=N^B1 occurs in any strong cell, it is at most
     C0 min(1,V log p/L);
 * if p>N^B0 occurs ONLY in weak cells, a bound of 1 applies
   above the largest weak cutoff. For the intermediate interval
   N^B0<p<=N^(C0 delta) allow a fixed constant per prime.
   For p>N^B1 in a strong cell, allow a fixed constant up to N^C.
These follow from (1) by using one appropriate slot and bounding
the others by constants. A fixed multiplicative enlargement in
the ratio of log thresholds costs only a constant in Mertens sums.
They are bounds per distinct prime, not independent savings for
every cell at that prime.

Split every matrix entry u_ij into a part b_ij supported at primes
which divide at least two different cells of the matrix, and a
part a_ij from primes in just one cell. All b parts together,
summed independently of the a parts, have bounded harmonic mass
with extra weight prod_{p|prod b_ij} C0. Indeed the total exponent
per occurring prime is at least two. Even inserting
(prod b_ij)^(1/4) leaves a convergent Euler product since
sum_p p^(-3/2)<infinity. In particular any b_ij>N^epsilon0
costs O(N^(-epsilon0/4)), negligible against any fixed log powers.
For this estimate take the crude independent bound for every a
cell given below. We may henceforth fix b parts all <=N^epsilon0,
with epsilon0 fixed small relative to c and the number of slots.

The a parts now obey independent nonnegative multiplicative bounds
F(a)/a. At each prime use the above local bound appropriate to its
one cell for every positive power. Coprimalities can then be
discarded. For a weak cell the unrestricted sum up to N^C is
O(poly(V)/delta), and for a strong cell O(poly(V)). For example
in the former the log of the product for p<=N^B0 is O(1+log V)
as in VaughanJointSieve (3), by the small-angle bound; above the
largest weak cutoff the first-degree coefficient is 1, so this
part of the product costs O(1/delta). Higher powers give a
convergent factor. All bounds include a=1.

Two refinements hold on an interval I of log_N length O(delta):
  weak:  sum_{log_N a in I} F(a)/a << poly(V);
  strong, a>=N^c': the same sum << poly(V) delta                  (3)
for fixed c'>0. For the weak version, split a into its primes
through N^(C0 delta) and the rest, enlarging C0 if needed to
include the weak thresholds. The first part has unrestricted
mass poly(V); the remaining number is N^(C0 delta)-rough. On
each doubled interval [X,2X) its harmonic mass excluding 1 is
O(1/(delta L)): below half the threshold none occur, otherwise
apply the elementary upper sieve with sieving primes through
min(X^.1,N^(C0 delta)) (or the trivial bound for bounded X).
There are O(1+delta L) doubled intervals. For the strong version
insert log a/(c' L) and open log a as the sum of v log p over
exact powers p^v || a. The complementary factor has unrestricted
mass poly(V). For each fixed complement, the degree-one sum of
log p/p over the translated interval costs O(1+delta L) by
Chebyshev on doubled intervals; higher powers contribute O(1)
by convergence. This proves (3).

## 2. The count of independent constraints

For every strong narrow row choose a cell where a_ij>=N^c'
with c' small depending on c and the slot count. Such a cell
exists by the row lower bound and small b parts. There are only
a bounded number of choices. Its interval from the row product
saves delta by (3). These chosen cells are distinct. To avoid
interactions with the weak column constraints use the following
order of summation.

If r>=1 first fix all cells EXCEPT a spanning tree of the complete
bipartite graph on the r weak rows and r weak columns. Ignore
all constraints except the weak row and column intervals for
these tree cells. Remove a leaf: with other edges fixed, its
incident entry has a translated interval of width O(delta).
Sum using (3), then retain the remaining constraints as follows:
the leaf-entry log lies in an interval with center determined by
the leaf and already fixed off-tree entries, independent of all
remaining tree entries. In its neighbor's constraint subtract
this center and enlarge the width by the leaf width. Iterate.
Equivalently delete any one vertex equation and invert the tree
incidence minor on the other rows and columns; it is unimodular,
and the bounded size gives intervals O(delta) for every tree
edge. Thus 2r-1 weak cells cost poly(V) rather than poly(V)/delta.
The other r^2-(2r-1)=(r-1)^2 weak cells use the unrestricted bound.
All strong narrow row constraints are independent of the tree,
so they may now be used to sum the chosen large a_ij in each
such row; the other strong cells cost poly(V). This proves (2),
including r=0 by omitting the tree.

## 3. Masks, lower frequencies and the exact meaning of (1)

For a divisor weight mu(d) f(log_N d/b) supported through N^b,
keep the prime restriction Pmax(d)<=N^b BEFORE Fourier separation.
Expand f by its ordinary Fourier integral; the divisor sum on n
in a mode of frequency t then has absolute value
       prod_{p|n,p<=N^b}|1-exp(i t log p/(b L))|.
In a Poisson-conjugated term (4) of VaughanJointSieve, expansion
of the l mask supplies an additional phase on d; a mask of width
delta in log_N contributes a bounded multiple of 1/delta to
that frequency before normalization by L, which is compatible
with (1) for WEAK slots b comparable to delta. For direct strong
slots, do not apply this narrow phase to the divisor itself: a
narrow mask in n can be retained as is. Uniform Schwartz decay
of the scaled Fourier weights absorbs poly(V). The same argument
applies with direct rough indicators. The above is an energy
lemma: a separate exact decomposition must justify the use of
weak and strong slots in the arithmetic sum.

For a weak dual slot on mdj of exponent x+O(delta), m,d<=N^O(delta)
and |u|<=L^C in VaughanJointSieve, the modes l much below
 A N^(-x-C1 delta)
are negligible when delta L>=C2 log L and the constants are
chosen sufficiently large for the desired log saving. In the
Poisson integral with X about N^x/(md), the absolute integral is
O(sqrt(X) L^C3) by direct integration; relative to the normalized
sqrt(p/l) weight the cost is <=L^C3 sqrt(l X/p). The low tail
therefore has an arbitrarily large log saving after taking
C1,C2 large. One must apply this inside a moment bound, not
sum the l,d coefficients in absolute value. Explicitly separate
d by a Fourier expansion or keep its sum inside the coefficient
at n=d l after conjugating as follows. In physical variables the
kernel is a constant times
 (md)^(-1/2+i u) integral y^(-1/2-i u) W(log_N y)
                                      e(-l y/(pmd)) dy.
For the low range expand the exponential by its absolutely
converging Taylor series (on the support l y/(pmd)<<1) and use
absolute values for the resulting scalar integrals. Each term
separates d and l exactly, and p occurs only in scalar factors.
Conjugate the l polynomial as before. The normalized coefficient
at n is bounded by tau(n)/sqrt(n) times the small factor above,
with harmless log powers, uniformly on the full low range.
Higher Taylor terms give a convergent series by the factorial
and the support bound. The crude ordinary multiplicative large
sieve at length <=A^(2-c4 delta) gives at most a fixed log loss
for each relevant product by the fixed divisor-square bound
(with fixed number of slots). This argument assumes the same
length condition for the buckets before and after low truncation.
It does not give the stated log saving if delta L is bounded.
