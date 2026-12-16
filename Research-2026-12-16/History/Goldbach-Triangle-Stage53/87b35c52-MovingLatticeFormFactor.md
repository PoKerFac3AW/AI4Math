# A single simple point set matching the fixed-range form factor while violating (B)

This is a counterexample to an implication for GENERAL point sets.
It is not a counterexample to RH, to PCC, to Montgomery's conjecture
for the actual zeros, or to the Goldbach estimate. It explains why a
proof based only on the listed statistical inputs cannot suffice.
The construction is a mathematical derivation, not Lean-checked.

Write M(v)=(v/(2 pi))log(v/(2 pi e)). There exists a locally finite
simple set Gamma of positive real ordinates with all of the following:

1. N(v)=M(v)+O(log(v)/log log(v)) at all sufficiently large v.
2. On (T,2T], T=2^t, normalized differences at density
   R=log(2T)/(2 pi) satisfy fixed continuous compact-test sine-kernel
   pair correlation with off-diagonal density 1-sinc(pi u)^2.
3. With w(u)=4/(4+u^2) and ordered pairs, for every fixed A>=1,
   uniformly for 0<=s<=A log V, B=log V,
   F(s,V):=sum_{0<gamma,gamma'<=V} w(gamma-gamma') exp(i s(gamma-gamma'))
     = V/(2 pi) [B^2 exp(-2s) + min(s,B)] (1+O_A(1/B)).              (1)
   Thus x=exp(s) has the Montgomery ramp through x=V and a plateau
   on every fixed V<=x<=V^A. For comparison see (22)-(24) in
   https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf .
4. Condition (B) of DyadicPairTriangle.md fails on a subsequence
   j_n=ceil(n log n), n=4^l. In fact the sum there is >> n^3;
   its required budget is O(j_n^2). No uniform tail exponent
   1+epsilon for the normalized signed budget over j<=J follows
   from 1-3 above.

The idea is to use independent finite discrete circular projection
ensembles on short blocks, with a common fine mesh on selected groups
of heights. This develops the lattice-mimicry idea from
https://arxiv.org/abs/1905.12123 with mesh tending to zero. The
finite projection and Bernoulli facts used below are also explained in
https://arxiv.org/abs/math/0503110. We give the required estimates.

## Construction

Start above a sufficiently large dyadic boundary. On each shell
(T,2T], T=2^t, take mesh h=2 pi/(j_n log 2) if n<=t<=2n for one of
the disjoint groups n=4^l. On all other shells use h=1/(t log t).
Then h is comparable to 1/(t log t) throughout. Grid points are
integer multiples of h in physical height, not measured from a
different origin in each block.

Partition the shell into consecutive intervals I=(a,b] of lengths
H comparable to t^12 (divide into ceil(T/t^12) equal intervals).
There are m=H/h+O(1) grid points in each. Set
 n_I=floor(M(b))-floor(M(a)), r=n_I/(mh), p=n_I/m=r h.
Then 0<n_I<m, r=log(a/(2 pi))/(2 pi)+O(1/H+t h/H+H/T)
by the mean value theorem; uniformly 2 pi r=log T+O(1).
Take an independent random subset of each grid of exactly n_I
points with projection kernel on sites u,v=1,...,m
 K(u,v)=m^(-1) sum_{l=0}^{n_I-1} exp(2 pi i l (u-v)/m).
This is an orthogonal projection of rank n_I. The probability of a
subset of size n_I is its principal determinant; Cauchy-Binet gives
normalization and the inclusion probabilities for k distinct sites
are their k by k principal determinants. In particular each site
is occupied with probability p and distinct pairs with probability
p^2-|K(u,v)|^2.

## Uniform counting error

Every completed block has its prescribed number; the difference
from the cumulative main term at all block edges is O(1). For
a prefix of one grid the count is a sum of independent Bernoulli
variables in distribution: its generating function is
det(I+(z-1)K_prefix), so the parameters are the eigenvalues of
the compression, all in [0,1]. Its variance is
 sum_{u in prefix, v outside} |K(u,v)|^2 << log(2m),
because projection gives the equality, the kernel is O(1/d) at
nonzero circular distance d<=m/2 by the geometric series, and
O(d) ordered pairs at that distance cross the two prefix edges.
The expectation at any height y in I is r(y-a)+O(p), which
differs from M(y)-M(a) by O(1) uniformly (the curvature costs
O(H^2/T), and n_I differs from the main increment by O(1)).

For completeness the centered Bernoulli sum W with variance V0
satisfies E exp(zW)<=exp(V0(e^z-1-z)) for z>=0, by expanding each
centered variable, whose absolute moments of order >=2 are at most
its variance; the same holds for -W. Take z=(log t)/2 and threshold
C t/log t to obtain a two-sided tail at most
 2 exp(-Ct/2+O(sqrt(t)log t)).
There are O(2^t t log t) grid prefixes in the entire shell, so for
C large the failure probabilities are summable. Almost surely this
gives 1 for all heights, including points between grid sites.

## A single complete block: expected form factor

For each complete block write L=2 pi r, Q=2 pi/h and
 g(y)=w(y) exp(i s y). The diagonal contributes n_I. The other
terms have expectation
 sum_{0<|d|<m} (m-|d|) g(dh)
       (p^2 - sin(pi p d)^2/(m^2 sin(pi d/m)^2)).
For 0<|d|<=m/2 replace the kernel square by
 p^2 sinc(pi p d)^2 at error O(1/m^2) per pair, since
 csc^2(z)-1/z^2 is bounded there. The total error is O(1).
For |d|>m/2 bound either probability expression by O(p^2)
and use w(dh)<<H^(-2), at cost O(r^2). Extending the infinite
sum and replacing m-|d| by m costs
 O(p^2 (sum_{1<=d<m} d w(dh) + m sum_{d>=m} w(dh)))
   << r^2 log(2H).
The d=0 summand of the difference vanishes. Divide out n_I
in the main term to get
 1+p sum_{d in Z} g(dh)(1-sinc(pi r d h)^2).                       (2)

Poisson summation with frequencies exp(i s y) gives
 p sum_d g(dh) = L sum_{k in Z} exp(-2|s-kQ|),
 p sum_d g(dh) sinc(pi r d h)^2
   = sum_{k in Z} (P * tau_L)(s-kQ),
where P(y)=exp(-2|y|) has integral 1 and
tau_L(y)=(1-|y|/L)_+. These identities follow from
integral w(y) exp(i v y) dy=2 pi exp(-2|v|) and the triangular
transform of sinc squared. Both periodized series converge
absolutely, so classical Poisson summation suffices.

For |s|<=A' log T and fixed A', Q/log T tends to infinity, so
all k!=0 terms here are O_{A'}(exp(-c t log t)). For k=0,
write tau_L using the second difference of |s| and use
 (P*|.|)(s)=|s|+exp(-2|s|)/2.
For s>=0 this shows that (2) equals
 L exp(-2s) + min(s/L,1)
 + O((exp(-2s)+exp(-2|s-L|))/L + exp(-c t log t)).
Multiplying by n_I and replacing mh with H therefore gives the
block expectation
 H/(2 pi) [L^2 exp(-2s)+min(s,L)]
 + O(H(exp(-2s)+exp(-2|s-L|)) + t^2 log(2H)).                      (3)
The replacement mh=H+O(h) was absorbed in the last term.

## Uniform concentration and boundaries

Each complete block's form factor has absolute value <= n_I^2
<< t^26, with derivative in s of absolute value << t^38 since
the height diameter is O(t^12). For a fixed frequency the centered
real block contributions are independent, with variance sum over
the shell O(T t^52). Kolmogorov's maximal inequality on partial
sums ordered by block endpoints gives failure probability
O(t^52/T) for a maximum deviation greater than T. The elementary
inequality follows by splitting at the first exit, using independence
and zero mean of the remaining sum in its second moment.
Take a grid of spacing t^(-45) over [0,t^2]; its size is polynomial.
The derivative bound for all blocks and their expectations is at
most O(T t^38), so Borel-Cantelli gives almost surely an O(T)
deviation for every partial union of complete blocks on the shell,
simultaneously in all s in [0,t^2], for all large t. In fact the
same argument with threshold T/t^3 gives O(T/t^3), which we use.

For all ordinates up to V every unit interval has O(B log(2B))
available sites by the mesh bound, B=log V. At any block boundary,
the absolute cross-pair weight is
 O((B log(2B))^2 sum_{0<=i,j<=ceil(V)} (1+(i+j)^2)^(-1))
 = O((B log(2B))^2 (1+B)).
Here i,j are successive unit interval indices on opposite sides.
Summing over boundaries overcounts pairs crossing multiple edges,
which is harmless. For heights above sqrt(V) there are O(V/B^12)
boundaries. A last incomplete block costs at most O(B^26) internally.
Heights <=sqrt(V), including their cross terms with other points,
can be discarded with absolute cost O(sqrt(V)(B log(2B))^2)
by summing w over all points from a single unit interval at a time.
One can discard whole dyadic shells through the first dyadic
boundary above sqrt(V) with the same estimate. All the boundary
and low-height costs are O(V/B^3).

## Accumulation to the cumulative Montgomery law

For shells retained above sqrt(V), all 0<=s<=A B are in the range
of (3) for a fixed A' depending only on A. Sum the concentration,
boundary, and t^2 log(2H) costs to obtain O_A(V/B^3).
To see the main terms precisely, the block lengths on a shell of
height T have sum at most T, and L=log T+O(1). Consequently
 sum_I H L^2 = V B^2 + O(V B),
by geometric summation with loss O(B(1+log(V/T))) per unit
length; the discarded small interval and last block are negligible.
For the second main term, on the retained shells if s<=B/3,
min(s,L)=s; otherwise
 sum_I H |min(s,L)-min(s,B)| << V
by the same geometric argument. Finally
 sum_I H exp(-2|s-L|) << V/B^3 for s<=B/3,
and the trivial O(V) suffices otherwise. Hence for s<=B/3 the
combined error is O(V B exp(-2s)+V/B^3); for s>B/3 it is
O_A(V). These imply (1), since B^2 exp(-2s)+min(s,B) is
bounded below by 1 for large B and by B/3 in the second range.
The same probability-one event handles every fixed A as the
concentration grid was chosen up to t^2.

## Fixed-test PCC and moving resonances

For compact continuous f, the expected off-diagonal pair sum
within each block, tested at f(R(gamma-gamma')), divided by n_I,
is
 p sum_d f(R d h) (1-sinc(pi p d)^2) + o(1).
The error follows from the shorter support |d|=O(1/(Rh))=O(log t)
and the above kernel bound, uniformly over blocks. As p=r h,
r/R -> 1 uniformly and R h ->0, this is a Riemann sum tending
to the sine-kernel integral. Cross-block contributions for the
fixed support are negligible by the same edge estimates. Independent
bounded block sums and Chebyshev give almost sure convergence for
a countable dense family of tests, then for every compact continuous
test using majorants as in MovingPCCWindow.md. This proves 2.

On the selected t in [n,2n], every point is a multiple of
2 pi/(j_n log 2). At s=j_n log 2 all phases agree. The full
triangular form on a shell is >> T t^2 by counting in disjoint
half-unit windows and Cauchy, using N(2T)-N(T) comparable to T t.
The microscopic pairs cost only O(Tt) by fixed-test PCC, uniformly
for sufficiently large t. All selected heights lie in the required
(B) range for large n. The other heights contribute at worst
-O(j_n^2) by triangular positivity after removing microscopic pairs.
Thus the signed budget is >> n^3 while j_n^2 is of order n^2 log^2 n.
In particular at J=j_n one out of J exponents has normalized
(B) statistic at least c n/log^2 n. This is incompatible with
a bound C_epsilon lambda^(-1-epsilon) for the fraction of j<=J
with normalized statistic above lambda, for any fixed epsilon>0.
The same obstruction holds for E_j/j^2 in DyadicMaximalAverage.md:
at the resonant frequency the integral of |P_t|^2 over [-2,2]
dominates a positive constant times the full triangular form with
kernel in frequency (1-|v|/2)_+. Its transform is nonnegative
and bounded below on gaps <=1/2. This uses no arithmetic relation
to the original S(N), so no counterexample for the actual
Goldbach sum or its high moments has been established.
