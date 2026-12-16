# Summing the exceptional quartic bands, and a wider moving profile

Ordinary RH. This follows from BlueHarperSparseCenters (BSCe),
BlueHarperQuarticSignal (BQS), MirrorCubicProfile (MCP) and the
axis restoration of SharpMirrorEntireSquare. Let M be large and
consider ALL integer X with M<=log X<=2M. A band denotes one
unit interval of log X. Use only active middle shells (so m/X lies in (0,1/2) even
on the fixed doubled smooth majorant for sufficiently large X).
Fix T dyadic, L=log T, J=log L.
The chosen shell majorant is uniform in X as in BSCe.

## 1. Full quartic edge with at most O_K(M^(1/4)) exceptional bands

On every nonempty middle shell remove all the original mixed and
large-large terms (both lcm conventions allowed) with
                 max(q,q')<=T^(4/7+K L^(-1/4)).
Then the sum of the absolute values of the removed shell integrals
is O_K(X log^2 X), simultaneously at **every integer center outside
O_K(M^(1/4)) unit bands**. The corresponding assertion for freely
lowered upper endpoints, chosen per shell and center, has at most
O_K(M^(1/4) log^2 M) exceptional bands. This is not deterministic
coverage of a specified integer.

Indeed T<X^.86 gives no nonempty terms. For T<X^(7/8) the
nonempty range has O_K(M^.75) shells per X and is paid directly,
for all X, by MCP. For the other shells Q=sqrt(X log(2X))
lies below the cubic bound T^(4/7+L^(-1/3)). Thus the small
side through Q has squared norm O(X M) uniformly. A sharp
interval up to the stated upper cutoff has by BQS squared norm
O_K(X M + ||P22||^2); subtraction of the small side uses the
same positive norm. In particular Q, which varies with X,
does not require a maximal estimate in the fixed-cutoff result.
For a lowered cutoff below Q the original pairing is empty.

Let E_X be the sum over these latter shells of ||P22||^2/X.
For the maximal assertion take the supremum separately on each
shell. Select one integer X violating E_X<=M^2 in each band
where such a violation occurs. Split these bands by parity.
In each class the selected log centers are spaced at least one
apart. For each T use BSCe on the applicable sublist. Since
there are O(M) possible T and L comparable to M, the total E_X
over the list is O_K(M^(2+1/4)), with the additional log^2 M
in the maximal case. Division by M^2 proves the stated counts.
At all remaining centers, sum the unprojected costs by Cauchy
and restore the diagonal and lcm cuts as in MCP. For an increment
K (log(2X))^(-1/4) instead, use the lowered-cutoff version
with a sufficiently enlarged K.

## 2. Wider but less sparse

One can also use h=h(T) in [L^(-1/4), 1/(2000 J)] in the fixed
upper cutoff T^(4/7+h). For this extension use directly the SCS
partition as in MCP, not the P22 reduction. The following bound
is sufficient:
      sum_j ( ||P([2,T^(4/7+h)]; X_j)||^2/X_j - C L )_+
                         << L (1+L h^3),                          (1)
on separated log centers. Here C is an absolute constant for
the fixed shell family. We detail the extra point that physical
axes of the removed fields must not be estimated by their Gram
cost TIMES L at each center.

In SCS all error fields using positive Gram cost larger than
one, before the final off-axis argument, can be taken to have
COMMON arithmetic coefficients independent of X: replace b_q
by mu/phi first on the upper small-Y portion at normalized
power cost. The marked-prime threshold, interval, HB coefficients
and doubled products now depend only on T. For the true narrow
prime class the squared Gram cost is O((1+z L)(h+1/L)^2)
with z=100h. For x=1 it is bounded. Remove the single-prime
constant term as in BQS by elementary small frequency separation.
For the bad rough HB boxes the same cost follows from SCS (2)
with fixed U0. In both nontrivial cases the cost is O(1+L h^3).
On the physical shift-zero axis, both the narrow prime and the
bad rough HB fields have boundedly many choices of rough t|n
and bounded coefficients before the x sum (U0 fixed). The exact
large sieve argument of BQS sections 2 and 4 therefore costs
O(X L) uniformly, as x<=T^z. For the narrow prime class this
uses the original c_B expansion as in SMS, allowing all divisors
of B. The positive frequency-axis majorant costs at most
O(X J^2 (1+L h^3))=O(X L). Thus the remaining SCS vectors obey
O(X L) individually at every center, since the sieve errors
still have arbitrary log savings and all margins of MCP apply.
The constant term also has the required axis bounds directly
by the same small-denominator large sieve and sigma_1 estimate.

For each of the removed fields apply BSCe (3) with its own Gram
cost: the proof applies verbatim to the BRS nonsquarefree
Ramanujan inversion with coefficients O(T^o(1)/v), length
<=T^.58 and no term at v=1. These hypotheses hold for the bad
rough HB field by SCS (2) and x>1. Sum the fixed number of norm
bounds, proving (1). Uniform smallness h<=1/(2000 J) ensures
the fixed initial rough cutoff exceeds z for large M and
the intermediate threshold 1/J also exceeds z.

## 3. All active shells, without a moving-Q loss

For completeness the true lower interval up to Q always costs
O(X L) in squared norm when T>=X^.86 is active. In fact group
q<=sqrt(X) together and use doubled blocks R<q<=2R above it,
clipped at Q. Only fractions within O(L^3/X) of the majorant
support matter; at each q their count is O(q T/X), since there
are none for q T/X smaller than a fixed constant. Replace each
remaining shifted kernel with its full periodic polynomial at
negligible error on the shell. If a group has maximal denominator
V, the fractions are spaced modulo one by at least V^-2.
Integrate the selected full polynomials on a whole period to
majorize the shell, paying X/T. Parseval in alpha and the dual
additive large sieve on n<=2X then give an upper bound
  << (X+V^2) sum_{q in group} q/phi(q)^2
using |b_q|<<1/phi(q) and |a_X|<=1. The sum is O(L) in the first
group and O(1) in each higher group by the convergent-divisor
expansion of the elementary mean. Thus the first cost is O(X L),
and the higher square roots sum geometrically to O(Q).
This works for any subset of these small denominators; there
is no assumption of positivity of a signed cross.

Consequently the same summation as in section 1 now gives
at most O(1+M H^3) exceptional bands over ALL active shells
for H an upper bound on h throughout the dyadic list. The
full upper cutoff at each T is fixed independently of X.
For the small interval use this large sieve; for the large
one subtract the small from the fixed full interval within
the positive norm. Restore the lcm test as in MCP.
For example H=1/(3000 log(2M)) permits only O(M/log^3 M)
exceptional bands.

For arbitrary moving upper cutoffs, in each of the two removed
fields allow any upper endpoint in the interval of width 2h
in exponent.
On true q the binary interval proof of BSCe applies. On bad
rough tuples partition by the ORIGINAL product q=x t, not
by its Ramanujan expansion. The sum of squared Gram costs
over disjoint nodes is still bounded by O(1+L h^3) by the
positive RHS of SCS (2), since the same (x,t) belongs to one
node. In the two boundary cells of log width L^-4, at fixed
x the unrestricted reciprocal t mass is O(L^-4+T^(-.5))
and tau(t) and the multiplicities are bounded by constants
on U0-rough integers. Thus VHW at each center pays these
boundaries with room to spare. The remaining SCS proof has
uniform sharp cuts, including the physical diagonal estimates
just given. This proves the maximal version of (1) with an
extra J^2 on its RHS. Therefore the whole square, now with
arbitrary upper cutoffs including all lower T, has
          O((1+M H^3) log^2 M)
exceptional bands. In particular H=1/(3000 log(2M)) yields
O(M/log M) exceptional bands, a vanishing proportion. This
last, less sparse statement is on substantially wider powers
than the quartic edge. None of these counts locates a possible
individual exceptional X.

