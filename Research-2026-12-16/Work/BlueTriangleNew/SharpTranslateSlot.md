# The fourth translate moment coupled to a single arithmetic slot

Paper proof for the actual fixed N. No Dirichlet GRH.
This fills the five-half-slot obstruction throughout
             9/37 + rho <= h < 1/4                              (0)
for every fixed rho>0. It does not cover the lower part of that
obstruction or prove the whole triangle.

Use SharpTranslateFourth and SharpSingleVariance notation. Fix
sigma>0, A^(.33)<=K=A/H<=A^(5/14-sigma), A^2<=N<=A^3.
Use a fixed e>0 sufficiently small compared with sigma and with
the fixed prime saving in SharpTranslateFourth (2). Let
 B(chi)=sum_r b_r chi(r),  G(alpha)=sum_r b_r e(r alpha).
Assume
  b_r=r^(-1/2-it) W(log_A r) sum_{d|r,d<=A^e} a_d,
  |a_d|<=1, |t|<=A^o(1),
with support inside A^(.5-e)<=r<=A^(.5+e)=R, and a smooth W
with each fixed derivative O(A^o(1)). Suppose the square mass
sum |b_r|^2 <= U. Harmless polynomial factors in fixed reciprocal
frequencies in the previously proved mass bounds can be included
in U. We prove
       integral |T(chi)|^4 |B(chi)|^2 dmu/A
                   << H^2 (U+A^(-c))                            (1)
for some c>0, where dmu sums log(p)/(p-1) over nonprincipal
characters modulo the primes A<=p<2A. The constants in the
power term can depend on finitely many symbol bounds.
The weak condition on U causes no normalization issue: the diagonal
will use the actual U and every other term saves a power using
just the structural hypotheses.

## 1. Reduction and the diagonal convention

Complete T by SharpTranslateFourth and separate the two signs
by |x+y|^4<=8(|x|^4+|y|^4). For the square of one completed
polynomial the multiplicative frequency is n=k l, and the
actual additive phase is e(plus or minus (k+l)N/p), where
 K/2<=k,l<=4K.
The amplitude before 1/K is bounded with bounded derivatives in
p/A; harmless unit Gauss factors disappear. As in SharpSingleVariance,
one may separate p/A by an absolutely convergent Fourier expansion,
using Minkowski for the squared norm of the product with B.
It suffices to use arbitrary coefficients |v_kl|<=1 independent of p.
By the Gauss conversion, after division by H^2 it suffices to bound
 A^(-2) sum_p log p sum_{a=1}^{p-1} |F_p(a/p)|^2,
 F_p(alpha)=K^(-1) sum_{k,l} v_kl e((k+l)N/p) G(k l alpha).         (2)
The minus convention is identical. Use positive local Sobolev
sampling as in that note with X=32 K^2 R. Its two inputs are (2)
and the same expression with b_r replaced by r b_r/R and v_kl by
kl v_kl/(32K^2). The assumptions still hold with U unchanged as
upper bound. The derivative of the extra physical weight is
polylogarithmic in A on support. We keep the same D_p,m_p,E,
and (3) of SharpSingleVariance:
 V_j=sum_p log p e(jN/p)(D_p-m_p),      integral |V_j|^2<< X A^2 L,
where L=log(2A). Indeed X<=A^(2-eta) with a fixed margin.
Here j=k+l-k'-l', including j=0.

Reserve as diagonal ONLY (k',l')=(k,l) or (l,k); charge by twice
the positive diagonal. With D_p this costs O(U) in (2): permute
a by k l modulo p, then use the additive prime large sieve for G
at each fixed translated argument, or directly use Parseval
modulo p since R<p (including a=0 for this upper bound).
Integrate the Sobolev shift against its fixed kernel. The constant
measure m_p on the whole circle costs O(U) by ordinary Parseval.

## 2. All constant modes

Before separating pairs the m_p sum is nonnegative. Extend it
from E to the full circle. The surviving relation is n r=n' r',
where n=k l and n'=k'l'. If j!=0 then the prime sum with the
weight m_p/A saves A^(-c0) after normalization by A, by
SharpTranslateFourth (2), since A<=|j|N/A<=8 A^(2.4).
The remaining absolute cost is A^o(1): group by n r and apply
Cauchy over its at most tau_3(n r) factorizations, using the
divisor bound and sum |b_r|^2<<A^o(1).

For j=0 outside the reserved diagonal, n!=n' since equal sum
and product determine an unordered pair. Write g=gcd(n,n').
The total weight of r,r' with n r=n' r' is
 << A^o(1) g/K^2
by writing r=n' v/g, r'=n v/g and summing 1/v. We record the
following estimate for repeated use:
 sum_{k+l=k'+l', n!=n'} gcd(n,n') << K^(3.85+o(1)).               (3)
For g<=K^1.7 fix k,l and a divisor g of n. Since g divides n',
assign g=u v, u|k', v|l'. The fixed sum puts k' in one residue
class modulo lcm(u,v)>=sqrt(g), if compatible. The weighted
cost at k,l is <=K^o(1) max_{g<=K^1.7}(g+K sqrt(g)).
Summing k,l gives the stated exponent.

For g>K^1.7 put h1=n/g,h2=n'/g, distinct and O(K^.3). Fix
k,h1,h2. From h2 k l=h1 k'(k+l-k') obtain
  (h2 k-h1 k') l=h1 k'(k-k').
The parenthesis cannot vanish: that would force k=k' and h1=h2.
It divides h2(h1-h2) k^2 after multiplying by h1 and reducing
modulo the parenthesis. Thus k' has K^o(1) possibilities, and
each determines l,l'. There are O(K^1.6) choices before the
divisor step and g<<K^2, proving (3). The constant j=0 remainder
is now O(K^(-.15+o(1))) including the factor K^(-2) in (2).

## 3. One-slot arcs

Open d in G and apply Poisson in r/d. A retained term has the form
 a_d/d integral x^(-1/2-it) W(log_A x)
                       e((n alpha-b/d)x) dx,                     (4)
for an integer b, where n=k l. It has absolute size
 <<A^(.25+e/2+o(1)).
By repeated integration by parts on doubled intervals all terms
outside |n alpha-b/d|<=A^(-.5+2e) together are negligible to
arbitrary order. Indeed x>=A^(.5-e) and the tail spacing is 1/d.
There is at most one b per d inside this cutoff. As a function of
alpha each term is localized near a circle centre c/q=b/(dn)
reduced, q|d n, of radius at most
             w=10 A^(-.5+2e)/K^2.
A fixed term's amplitude depends only on the displacement and
d,n, not the numerator c. Terms may be cut sharply at the indicated
distance, as no Sobolev derivative falls on that cut. Periodic
representatives are understood (b is allowed every integer).
For fixed d,n,q|d n, every reduced numerator occurs once. Notice
q<<K^2 A^e<A and 1/X<=w. No large individual rectangular partition
cost has been put on the reserved diagonal.

## 4. Equal centres in the remaining centered variance

First use D_p directly, not an absolute upper bound on V_j.
For fixed d,d',k,l,k',l', common denominators q divide
gcd(d n,d'n'). As in SharpCommonCentres section 1, write
 alpha=a/p+u/X,    alpha-c/q=z/(p q)+u/X,
 |u|<=1, 0<|z|<<A q w, (z,q)=1.
Every such z and p give one pair a,c after imposing the retained
displacement cuts; p cannot divide z since q w=o(1).
The prime weight is unrestricted. For j!=0 apply the reciprocal
prime estimate with partial summation. The product of (4) and its
opposite-side conjugate has sup norm and total variation in p/A
bounded by A^(.5+O(e)+o(1)), since the arguments are monotone
and their dimensionless ranges n w R are O(A^(3e)).
The exact interval cuts cost bounded jumps. For j=0 use Chebyshev.
For m_p on E the same bounds follow since the integration domains
are independent of p and the q centres have total length O(q w).
Including A^(-2) K^(-2), for both terms the resulting bound is
 << A^(O(e)+o(1)) K^(-4)
    sum_{k,l,k',l'} gcd(n,n') [1_{j=0}+A^(-c0) 1_{j!=0}],          (5)
omitting the reserved diagonal. Here we summed the divisor q using
gcd(d n,d'n')<=d d' gcd(n,n'), and summed both d,d'<=A^e.
All O(e) constants are absolute (e.g. 30 suffices).
For j=0 use (3); for j!=0 use the unrestricted estimate
 sum_{n,n'<=16K^2} tau(n) tau(n') gcd(n,n') << K^(4+o(1)),
by grouping over common divisors. This proves a fixed power saving.

## 5. Different centres

Put M0=K^2/A^(.5). For fixed k,l,k',l',d,d', the integral of
the squared modulus of the product of the two DIFFERENT-centre
terms is << A^(O(e)+o(1)). Indeed the two unreduced denominators
are d n and d'n'; the number of ordered pairs of distinct grid
points within 2w is O(d n d'n' w), by the lcm argument in
SharpCommonCentres section 2. Each intersection has length O(w),
and the squared product of the amplitudes is O(A^(1+2e+o(1))).
Their product has the asserted size. The same holds on E.

For a given alpha supporting at least two distinct centres,
each active denominator q is at least a constant times
  1/(w K^2 A^e) >> A^(.5-3e)
by Farey spacing against a different centre. In q~Q the count
of centres is O(1+Q^2 w). For each, the count of d,k,l is at most
 A^(O(e)+o(1)) K^2/Q:
for each d, n is divisible by q/gcd(q,d), and each n has at
most tau(n) representations. Therefore the total number of
active terms is at most
 A^(O(e)+o(1)) max_{A^(.5-3e) << Q << K^2 A^e}
                  (K^2/Q+K^2 Q w)
          << A^(O(e)+o(1)) M0.
This is simultaneous over all j; no heuristic about shifted
multiplicative products is needed.

Write S_j for the different-centre sum at fixed j with the
factor K^(-2). There are thus at most A^(O(e)+o(1)) M0^2
summands at each alpha. Cauchy and the preceding integral bound,
summed over the O(K^4 A^(2e)) possible input tuples, imply
  sum_{|j|<=8K} integral_E |S_j|^2 << A^(O(e)+o(1)) K^4/A.
Cauchy with V_j, including j=0, gives the squared relative cost
    << A^(O(e)+o(1)) K X L/A^2 * K^4/A
    << A^(O(e)+o(1)) K^7/A^2.5.
This saves a fixed power by the condition on K; the constants
in O(e) can again be bounded by 30. Together with sections 1-4
this proves (1).

## 6. Application to the five slots

For 9/37+rho<=h<1/4 and A in the critical band of SharpThreeBin,
log_A K=(1-3h)/(1-h)+o(1), lying between .33 and 5/14-sigma
for some fixed sigma>0. Apply (1) to one of the five exceptional
direct free slots, choosing the bin widths and the original joint
sieve exponent much smaller than e. In VaughanJointSieve the fixed
correction vector changes support by a negligible fixed exponent,
the normalized possible logarithm joins W, and the fixed Mellin
parameter can be restricted to polylogarithmic size by the Gevrey
bounds for the original F. The remaining four slots all use direct
polynomials. With normalized probability-scale measure, write the
absolute target as
 (|T|^4 |B_1|^2)^(1/4) |B_1|^(1/2) |B_2 B_3 B_4 B_5| |G_rest|.
The nine leftover half-copies of B_i can be allocated in three
groups of three, each group to the power 1/2. Put one copy of
G_rest into each of the first two. Every group length exponent
in units of A is at most 1.5+1/6+O(e)<2 by a fixed margin since
the five slots consume at least 2.5-O(e) and log_A N<=8/3+o(1).
Thus the other three fourth-Holder factors use precisely the
ordinary joint-sieve squared norms, with the original polynomial
dependence on the joint Fourier frequency. Restoring the single
logarithm and the Mellin cost gives O(A sqrt(N H) L J).
This proves the five-near-half contribution in (0). The nonexceptional
packing away from h=1/4 is SharpThreeBin; a uniform conclusion
arbitrarily close to 1/4 additionally requires the non-five-slot
packing to be uniform there. No claim about an unrestricted
triangle proof is made.

## 7. Improved threshold: K<=A^(.4-sigma), hence h>=3/13+rho

The following improvement suggested by the exact lane replaces
the last Cauchy estimate of section 5. Keep the same hypotheses,
but allow K up to A^(.4-sigma). All sections through the active
term count still apply: in particular q<<A^(.8+e)<A, q w=o(1),
X<<A^(1.3+e), and the reciprocal prime parameter bound remains valid.

At alpha let T_s count the individual active terms d,k,l,b in
(4) with k+l=s. We first verify
            integral sum_s T_s^2 << A^(O(e)+o(1)) M0.
For different centres there are O(K^3) input tuples k,l,k',l'
with equal sum. The distinct-grid estimate of section 5 WITHOUT
the amplitudes gives O(A^(-1+O(e))) integrated count per tuple
after summing d,d'. Hence this part is O(A^(O(e)) K^3/A),
which is sufficient since K<=sqrt(A).
For equal centres and fixed input tuples including d,d' there
are gcd(d n,d' n') possible grid points, each having overlap
O(w). Summing over equal-sum tuples the gcd costs
 A^(O(e)+o(1)) (K^4+K^3.85),
where the K^4 includes every ordered permutation on the diagonal
and the remainder is (3). Multiplication by w proves the claim.

Outside the set with at least two distinct centres all the
different-centre S_j vanish. Inside it sum_s T_s is bounded by
A^(O(e)+o(1)) M0 by section 5. The absolute value of S_j is at
most A^(O(e)+o(1)) M0^(-1) sum_s T_s T_(s-j), since the product
of amplitudes is at most A^(.5+O(e)+o(1)) before dividing by K^2.
The discrete Young inequality, or triangle inequality in l2 over
translates of the T sequence, gives
 sum_j |S_j|^2 <= A^(O(e)+o(1)) M0^(-2) (sum T_s)^2 sum T_s^2.
Integrating therefore costs only A^(O(e)+o(1)) M0, not M0^2.
The squared normalized variance is now bounded by
 A^(O(e)+o(1)) K X L/A^2 * M0 <= A^(O(e)+o(1)) K^5/A^2.
This proves (1) up to the improved threshold by taking e sufficiently
small relative to sigma and c0. Section 6 then applies unchanged
for 3/13+rho<=h<1/4. The argument is for this five-slot family;
the separate nonexceptional transition issue mentioned there remains.
