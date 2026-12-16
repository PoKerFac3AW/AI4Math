# A twelve-distinct-prime obstruction for the true reflected P22 product

Ordinary RH framework of BlueHarperQuarticSignal (BQS); the finite
cycle calculation itself needs no RH. This is a signed bilinear
criterion, NOT positive norm control of P22 or a claim that the
off-diagonal criterion is proved. Unlike a rank bound, it remembers
the actual X, both determinant indices and every arithmetic phase.

## 1. Concrete matrix before Cauchy

Use BQS with log T comparable to log X, X^.86<=T<=X, and its
notation p,p',x and I+. Write D=T^(4/7), P=T^(2/7), Z=T^(1/7).
In what follows a factor T^o(1) permits estimates for each fixed
epsilon>0 with a corresponding constant, including the Fourier
truncation below. On either side q=D T^o(1), x=T^o(1), the two
distinct large primes are P T^o(1). Consider ONLY the original
nonconjugated P22 times P22 on one active shell, restoring the
original phase e(X alpha). The diagonal q=q' and shallow pairs
may be treated separately as in BlueMirrorAssembly; equivalently
take distinct pairs with the required lcm cut. There is no
assumption that the small factors are coprime.

Freeze x,x' (only T^o(1) choices). A common large prime would
give lcm<=T^(6/7+o(1))<X, hence is impossible here. Put
  g=(x,x'), i=(x/g) p1 p2, j=(x'/g) p3 p4, p1<p2, p3<p4.
The rows and columns are these i and j subject to their own
intervals. In an entry require (i,j)=1 (equivalently no shared
large prime), and retain the prescribed lcm cut g i j>X or
g i j>X L^.05. Zero entries are allowed in all arguments below.

Apply VaughanMirrorSignedFull (VSF) section 1 verbatim. The
formulas there use only k<min(i,j), valid since
  1<=|k|<<L^3 g i j/X,    |h|<=H T^epsilon, H=X/T,
so |k| H <= Z T^o(1). The second cutoff uses rapid decay;
if the k range is empty there is nothing to prove. Extend the
k range to this upper bound with i,j replaced by their maxima,
setting the weight to zero outside the true support. For each
of the T^o(1) choices of divisors d,e of g set
  r=(d,e), d0=d/r, e0=e/r, c0=g/[d,e].
Take k=r u and c0|X+h; set M=(X+h)u/c0, a nonzero signed integer.
The condition (k,ij)=1 depends only on the frozen small parts,
as the primes exceed |k|. We have at most Z T^o(1) labels
lambda=(h,k), all M distinct: equality would force
 X |u-u'| <= 2 max |h| max |u| = o(X)
(where the left side denotes a product), hence u=u' and h=h'.
Use e_b(a)=exp(2 pi i a/b) and inv for modular inversion.

At fixed integration coordinate t=X(alpha-a/q) in VSF, set
  F_ij = D^(-1) sum_lambda W_ij(lambda)
              e_(e0 i)( M inv(d0 j) ).                           (1)
Here W includes the exact factors after the lift, with the
prefactor X/D^2 and any individual row and column weights
removed. Specifically one may leave b_q D and b_q' D as
external coefficients and put in W the two kernels divided
by X, evaluated at t/X and (t+X k/(g i j))/X, their cutoffs,
the normalized Fourier coefficient of the shell weight with
the translation e(h t/X), and the c0 and divisor signs. The
integration dt has length O(L^3). Each W is T^o(1) in magnitude
and total variation separately in the ordered i or j ranges
BEFORE the zero-entry masks (i,j)=1 and lcm. Indeed the only
moving kernel argument in the scaled variables changes by O(L^3)
on its effective support, and the normalized kernel derivatives
are bounded by its finite sum definition. The shell Fourier
weights have uniform scaled norms as in VSF. For a fixed row or
column the zero masks are independent of lambda. The endpoint
cuts imposed only on rows or columns can always be retained.
The actual integral is a sum and integral of
      (X/D) sum_{i,j} a_i F_ij b_j,   |a_i|,|b_j|<=T^o(1).        (2)
There are at most D T^o(1) rows and columns. Thus any fixed
power saving in the operator norm suffices for power saving
in the true product. We have not replaced the coherent sum
over lambda by a matrix with compound row index (i,lambda).

## 2. Exceptional labels and local operator norms

Drop any row where p1 p2 divides a nonzero M-M' for some pair
of labels. There are at most Z^2 T^o(1) such rows by the divisor
bound. Using |F_ij|<=ZT^o(1)/D their total normalized cost in
(2), after removing X, is at most T^o(1) Z^3/D=T^(-1/7+o(1)).
Drop the analogous columns for p3 p4 as well.

For each remaining row,
                    sum_j |F_ij|^2 <= T^o(1) Z/D.                (3)
In fact the M are distinct modulo e0 i. Expand each W along
the ordered j range by discrete partial summation, or the
following common binary partition. Split a prefix into at most
one dyadic interval at each depth. At that depth collect the
increment mass for each label on each interval; for each label
the sum of moduli over intervals is <=T^o(1) by variation.
For a fixed interval enlarge the j sum of the square of its
constant-coefficient trigonometric polynomial to complete
residue classes modulo e0 i, repeated T^o(1) times at most;
j -> inv(d0 j) is a permutation of units. Extend to all
residues after inversion. Orthogonality bounds this by
T^o(1) D times the squared coefficient sum. Intervals at the
same depth are disjoint. Summing their bounds and using
Cauchy over O(log T) depths proves (3), including the D^-2.
An arbitrary subset of valid j can be discarded in this step.
For columns use reciprocity, replacing the phase by
 e_(d0 j)(-M inv(e0 i)) e(M/(e0 i d0 j)).
The second factor has bounded-by-T^o(1) variation on effective
support, since M/(e0 i d0 j)=(X+h)k/(g i j). Hence the column
version of (3) also holds.

One may now discard all rows where either large prime divides
some M. Their number is <=Z P T^o(1), by factoring the labels
and allowing any second prime. Cauchy within each row by (3)
bounds their cost in (2), divided by X, by
   T^o(1) Z^(3/2) P/D = T^(-1/14+o(1)).
Similarly discard such columns. This last deletion is useful
for the exact conductor statement, not needed for (3).

On the resulting F let P_{a,p} project onto vertices whose
prime in the specified role a (first or second, on the proper
side) is p. For a fixed role these are disjoint projectors
summing to the identity. At most P T^o(1) vertices have the
same label in that role. From (3), with star the adjoint,
    ||F||_HS^2 <= Z T^o(1),
    ||P_{a,p} F||_op^2, ||F P_{a,p}||_op^2 <= T^o(1) P Z/D
                                           = T^(-1/7+o(1)).     (4)
Use the appropriate side in each inequality.

## 3. The arithmetic six-cycle and its collision estimate

Put S=||F||_{S6}, the Schatten six norm. Expand its sixth power:
 S^6 = sum_{i1,i2,i3,j1,j2,j3} prod_{a=1}^3
                F_(ia,ja) conjugate(F_(i(a+1),ja)), i4=i1.       (5)
Let W6 denote the same sum restricted to all TWELVE primes
in these six vertices pairwise distinct. We claim
 |S^6-W6| <= T^(-1/14+o(1)) S^3 + T^(-1/28+o(1)) S^(5/2).        (6)
This is cancellation in the sum of products; it is not a bound
for the sum of their absolute values.

Expand the distinctness restriction by inclusion-exclusion
over the fixed number of pairs of roles. For any nonempty list
of equalities choose one as distinguished. Equalities internal
to one vertex or across adjacent vertices give zero. All other
equalities EXCEPT the distinguished one are implemented exactly
by independent random signs on the possible primes, one sign
family for each equality, inserting the sign at both incidences.
The expectation of each pair is its equality indicator, even
for redundant equality graphs. Their products are diagonal
unitaries at the vertices. Keep those signs fixed for now.

The distinguished vertices cut the cycle into a short path
A of length r=2 or 3 and a long path B of length s=6-r. Use
projectors P_p and Q_p for the two distinguished roles. The
restricted trace is
         sum_p tr(P_p A Q_p B P_p).
With E=T^(-1/7+o(1)), (4) gives
 ||P_p A Q_p||_op <= E S^(r-2),
using the first and last edges and absorbing the unitary
diagonals. Moreover
 sum_p ||Q_p B P_p||_1 <= ||B||_1 <= ||F||_{Ss}^s,
where subscript 1 means nuclear norm. For the first inequality,
sum these blocks as a rectangular block diagonal operator. It is
an average of B multiplied on the left and right by matching
random sign diagonals, and nuclear norm is convex and unitarily
invariant. The second inequality is Schatten Holder along B.
For s=4 use ||F||_4^4 <= ||F||_HS S^3, and for s=3 use
||F||_3^3 <= ||F||_HS^(3/2) S^(3/2), by sequence Holder.
Inserting (4) proves (6), uniformly in the signs, hence also
after expectation and inclusion-exclusion. The sixth power
is chosen deliberately: at fourth power the estimate E||F||_HS^2
would have NO saving at these lengths.

In particular
             ||F||_op << |W6|^(1/6) + T^(-1/98+o(1)).           (7)
Indeed if either error in (6) exceeds S^6/4, solve for S;
otherwise S^6<=2|W6|. Conversely a norm T^(-o(1)) or greater
forces a twelve-distinct cycle of at least T^(-o(1)) in absolute
value. This is only a necessary condition, not an equivalence
for all matrices.

## 4. The remaining arithmetic invariant

At a column ja, after opening the two labels independently,
the exact phase in (5) simplifies to
  e_(e0 i i')( (M i'-M' i) inv(d0 j) ),                         (8)
where i=ia, i'=i(a+1), j=ja. All inverses exist even if i,i'
share small factors. Modulo each of the four distinct large
primes in i,i', the numerator is nonzero, by section 2. Thus
the reduced conductor includes all four large primes; there
are no hidden zero-frequency differences on these factors.
The reduced pair of phase residues at a fixed i,i' is injective
in the two labels: equality implies p1 p2 | M-M1 and similarly
for the two primes of i'. No automatic cancellation across
columns follows, as their labels and inversions are coupled.

The sufficient missing input is |W6|<<T^-delta with fixed
delta>0 uniformly in the above smooth weights and frozen
divisors, or an integrated counterpart sufficient in (2).
It is a complete injective-prime cycle with phases (8) and
weights (1), not a distribution of individual gaps or a
count of cycles. Indeed a diagonal change F_ij -> z_i w_j F_ij
by unit phases cancels identically in (5); the entry magnitudes
alone cannot tell the difference between all ones and a
Fourier matrix. Neither row energy nor a marginal probabilistic
law is a bound on W6. No such estimate is claimed here.

Source of the approach: the mounted openai/math snapshot at
231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/Combinatorics/Progressions/Polynomial/PhasePreservingCauchySchwarz.lean,
OAI.Erdos3.mean_square_family_eq_cross_re, makes explicit the
two-copy contraction with conjugation AFTER averaging. Here
three such contractions are closed cyclically and the labels
summed inside each entry. The tensor prices of family 379
(lean/docs/379.md) are monotone under local linear maps and
do not bound this phase-sensitive signed contraction. The
cycle removal argument above is a separate paper proof, not
a Lean import or a consequence of a tensor rank theorem.

