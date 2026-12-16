# Common rational centres and the two-denominator threshold

This paper estimate continues SharpSingleVariance and VaughanTwoSlotArc.
It concerns the centered off-diagonal variance of the genuine shifted
test, not just the constant or the k diagonal. No GRH is used.

Write K=A/H, A^(.33)<=K<=A^(.5+o(1)), A^2<=N<=A^3, and assume
the two smooth physical slots of VaughanTwoSlotArc, with fixed
small e0, have been cut into doubled rectangles i with products
R_i in [A^(1-2e0),A^(1+2e0)]. Let R_+,R_- be common upper and
lower bounds, X=4 K R_+ (enlarge by a fixed factor if necessary).
Use D_p,m_p,V_j,E and the positive-frequency k interval of
SharpSingleVariance (negative k have the same proof).
The contributions of the following parts of its final centered
off-diagonal expression save a fixed power of A. We allow different
rectangles on the two sides, and both Sobolev inputs of that note.
For each k consider the arc of k alpha=a/q+beta with
 (a,q)=1,   P=q(1+R_i |beta|)<=A^(.5-3 e0).
It is unique: two different such fractions would imply
 R_i <= 2 A^(1-6e0). These are valid arcs for the Poisson-main-term
argument of VaughanTwoSlotArc; that argument uses only the small
P bound. Associate the rational centre c/d to alpha by dividing
a/q by k, keeping the integer lift and reducing modulo one.
Then q=d/gcd(k,d) and |alpha-c/d|=|beta|/k on the circle.

* All pairs k!=k' in these arcs with the SAME centre c/d are
  controlled, without a product restriction on their P's.
* For different centres the result holds whenever
       P_1 P_2 <= A^(2-rho) R_-/(K^3 R_+)                       (1)
  for any fixed rho>0. For a single rectangle the ratio R_-/R_+
  can be taken equal to 1 up to absolute constants.
The remaining different-centre pairs and the minor-arc contribution
are not bounded by this result.

## 1. Same centre: remove the numerator before prime cancellation

Split q_i~Q_i and 1+R_i|beta_i|~B_i into doubled ranges; the
amplitude is bounded by
     A^o(1) sqrt(R_i)/(Q_i B_i)
and may have any additional fixed negative power of B_i by the
rapid decay in VaughanTwoSlotArc (2). All fixed logarithmic
powers from the rectangular sums are harmless. Let
 w_i=B_i/(K R_i), w=min(w_1,w_2).
A common centre requires distance O(w) from alpha. For each d,
the number of eligible k in the first range is at most
      A^o(1) K Q_1/d,                                             (2)
since q=d/gcd(k,d) divides d, and k is a multiple of d/q;
similarly on the other side. Always d<=4K min(Q_1,Q_2)<A.
All amplitude factors on the arc, apart from negligible errors,
depend on the displacement from c/d and NOT on c, including
the membership of either dyadic range.

For the D_p integral write alpha=a0/p+u/X, |u|<=1, 0<a0<p.
Parametrize the displacement by
           alpha-c/d=z/(p d)+u/X
modulo one, with the representative having small absolute value.
Here 0<|z|<<A d w, since w>=1/(K R_+) and d<A. Conversely,
for each such z coprime to d and each p~A, there is a unique
reduced c mod d such that c p=-z mod d and a unique a0 mod p.
No p divides z: indeed d w<<min_i(Q_i B_i/R_i)=o(1), so
|z|<p. This also treats d=1 with the circle convention. No
residue restriction on p survives. The zero case would be the
forbidden sample a0=0 since p is prime and d<p.

Fix u,z,d,k,k'. As p varies in [A,2A] the arc conditions cut
only boundedly many intervals since z/(pd)+u/X is monotone.
The common smooth amplitude has variation bounded by the product
of the displayed amplitude bounds times A^o(1): its normalized
arguments k R_i times the displacement vary by O(B_i) on the
retained sets, and arbitrary rapid derivative decay is available.
Thus apply SharpTranslateFourth (2) with F=(k-k')N to save
A^(-c0) for some fixed c0>0 in the prime sum, uniformly after
partial summation. The derivative range holds since
 A<=|F|/A<=4 A^(2.5+o(1)).
Combining the normalization, the z count, and (2), the cost at d
is at most
 A^(-2+o(1)) K^(-1) (K^2 Q_1 Q_2/d^2) (A d w)
      * A^(1-c0) sqrt(R_1 R_2)/(Q_1 Q_2 B_1 B_2)
 <= A^(-c0+o(1))/d.
Here K w sqrt(R_1 R_2)<=sqrt(B_1 B_2), also for unequal rectangles.
Integrating u with the fixed kernel and summing d preserves a power.

For the m_p integral over E the same estimate holds: alpha and
all masks, including E, are independent of p. Use the same prime
sum with m_p/A of bounded variation. At fixed d the whole length
of the union over numerators is O(d w), which compensates the
factor A in m_p in place of the z count. This proves the first
assertion for the actual centered V_j.

## 2. Different centres: variance with a local degree bound

For fixed k,k',q_1,q_2 the two unreduced centre grids have
denominators n_1=k q_1, n_2=k' q_2. Distinct centres at distance
O(max(w_i)) have at most O(n_1 n_2 max(w_i)) ordered occurrences:
the map taking the difference has image the grid of denominator
lcm(n_1,n_2), each value of multiplicity gcd(n_1,n_2), and zero
is omitted. Each intersection has length O(min(w_i)). The square
of the product of the two amplitudes therefore integrates to
 at most A^o(1) K^2 Q_1 Q_2 w_1 w_2 R_1 R_2
                      /(Q_1 Q_2 B_1 B_2)^2
 = A^o(1)/(Q_1 Q_2 B_1 B_2).
Summing the q_i costs at most A^o(1) per fixed k,k' pair.

For fixed alpha and j=k-k' there is a better count than K for
the terms inside the sum. Suppose Q_1<=Q_2 and put W=max(w_i).
If d is a first centre's reduced denominator, the presence of
a DIFFERENT second centre implies
         d >> 1/(W K Q_2),     d<<K Q_1.
In a doubled interval d~D, the number of reduced first centres
is O(1+D^2 W) by elementary Farey spacing. By (2) each occurs
at most A^o(1) K Q_1/D times. Therefore the number of k is
        <= A^o(1) K^2 Q_1 Q_2 W
        <= A^o(1) K Q_1 Q_2 B_1 B_2/R_-.
For Q_2<Q_1 count k' instead. This uses no estimate on the
distribution of N/p. The same bound applies with extra restrictions
such as (1).

Cauchy inside each S_j over these terms, followed by the preceding
integral count summed over O(K^2) ordered k pairs (canceled by the
K^(-2) normalization), gives
    sum_{j!=0} integral_E |S_j|^2
       <= A^o(1) K Q_1 Q_2 B_1 B_2/R_-.
For a nonempty selected block apply (1) up to constant factors.
The last expression is then <=A^(2-rho+o(1))/(K^2 R_+).
SharpSingleVariance (4) proves a power saving even after adding
the logarithmically many ranges. No arbitrary extension of a
signed main term over a truncated circle is used.


## 3. A positive estimate for the whole small-denominator group

There is no need to carry the mixed pairs between this group and
its complement. Choose a fixed small t>0 and Q>=1 satisfying
  Q(1+2 A^t R_+/R_-) <= A^(.5-3e0),
  Q^2(1+2 A^t R_+/R_-)^2 <= A^(2-rho) R_-/(K^3 R_+).
On the circle let C be the sum over all reduced a/q, q<=Q,
of the same smooth mask phi((theta-a/q)R_-/A^t), equal to 1
for absolute argument <=1, supported through 2, between 0 and 1.
These supports are disjoint by the displayed conditions. Use the
SAME C on all the rectangles. In SharpSingleVariance section 1,
after performing Sobolev, split each G(k alpha) into C G and
(1-C)G at that argument, for each of the two inputs. Cauchy may
be used BEFORE expanding the square. For the positive C G square
the claimed O(1) bound holds if the full G diagonal has that bound
and its integrated mass is bounded, as for the normalized direct
slots of VaughanJointSieve. This is not a bound for the complement.

Indeed the k diagonal with D_p keeps the full G bound since C<=1.
For the centered off-diagonal use sections 1 and 2 above with the
same mask. In section 1 it has bounded total variation and is
independent of the numerator. It remains to control the m_p part,
which can be extended to the whole circle BEFORE removing its
diagonal by positivity. The new diagonal costs O(1) by the G mass.
For the new off-diagonal it suffices to have additive Fourier
coefficients b'_r of C G with
     sum_{0<|r|<=A^3} tau(|r|) |b'_r|^2 <= A^o(1)
and negligible zero coefficient. These requirements can be checked
on the main term alone: the uniform arbitrary power errors in
VaughanTwoSlotArc give negligible integrated errors even against
the positive sampling measures and after all k sums.

For one rectangle, use G(theta)=sqrt(R) c(q) I(R beta) on the
retained arcs. The transformed coefficient is
  R^(-1/2) sum_{q<=Q} c(q) Ram_q(r)
       integral I(s) phi(s R_-/(R A^t)) e(-r s/R) ds,
where Ram_q(r) is the sum of e(-ar/q) over reduced numerators.
Removing phi costs arbitrary power decay by rapid decay of I;
the remaining integral is supported on r/R in a fixed compact
positive interval by Fourier inversion (the physical product xy).
This also proves the zero-frequency assertion. For r!=0,
 |sum_{q<=Q} c(q) Ram_q(r)|
       <= A^o(1) sum_{q<=Q} gcd(q,r)/q <= A^o(1)
in the displayed range by summing divisors. Tails beyond A^3
are negligible by repeated integration by parts in s with uniform
rapid decay; the same is true on the derivative input. Thus the
required square mass holds even after adding the logarithmically
many rectangles. As in SharpSingleVariance section 3, on the whole
circle the surviving relation is kr=k'r', so the elementary
divisor bound and the true reciprocal prime phase save a fixed
power on all these m_p off-diagonal terms.

In particular when R_i=A^(1+o(1)) and all sieve and shell margins
are sufficiently small in terms of rho, one can select
Q=A^(1-rho) K^(-3/2) throughout 1/3<=log_A K<=1/2+o(1).
This removes a genuine positive-frequency subfamily of the
original Sobolev norm, not merely its centered variance.
