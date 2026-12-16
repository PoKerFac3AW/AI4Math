
# Four-slot direct moment through and slightly past A^2

Paper addendum to VaughanJointSieve and SharpThreeBin. Keep the
joint sieve with FIXED sufficiently small gamma>0. Write
L=log(2A), J=log(2L), A the prime scale. In a five-half-slot
branch, if four distinct original slots have upper bounds U_i
in [A^.45,A^.55] satisfying
                  prod_{i=1}^4 U_i <= A^2 L^3,                    (1)
their DIRECT product has the required normalized second moment
O(1) after log factors are extracted as in VaughanJointSieve.
There is no power margin assumption. In particular all four
U_i<=sqrt(A) L^(.75) suffice; the fifth can be larger.
No lower bounds on the slots are needed. The estimate is uniform
for sharp upper cutoffs. This does NOT yet cover a collection of
five slots whose four smallest jointly violate (1).

## 1. A local mass saving per original slot

In the expansion of VaughanJointSieve equations (3)-(6), keep the
redundant hard support v_i<=U_i/m_i, with m_i<=N^gamma as there.
Do not Fourier-expand that restriction. The original fixed smooth
profiles, or sharp bounded direct restrictions, cause no loss.
For fixed Mellin and sieve Fourier parameters, suppress polynomial
factors in 2+max|b| from (5), integrable against the original smooth
weights. The absolute coefficient in a direct slot after removing
v^(-1/2) is bounded by
      prod_{p|v} min(2,B log(p)/L),   B>=1,
where B is at most a constant times 2+max|b|. Multiplying the
squared coefficient by tau_4(v), write
      f(v)=tau_4(v) prod_{p|v} min(4,B^2 log^2(p)/L^2).
Its harmonic mass to A^3 is O(poly(B)) by the same Euler product
as in VaughanJointSieve (split at A^(1/B)). There is also a local
bound for A^.2<=R<=S<=A^3:
        sum_{R<=v<=S} f(v)/v << poly(B) (1+log(S/R))/L.           (2)
Insert log v>>L on the left and sum over exact prime powers
p^j || v. By multiplicativity, the remaining factor u=v/p^j has
total harmonic mass O(poly(B)). For each u the inner sum of
j log(p) f(p^j)/p^j for R/u<=p^j<=S/u costs O(1+log(S/R)):
the powers j>=2 are summable absolutely and the primes follow
from Chebyshev on doubled intervals. This proves (2).

Write c(n) for the normalized product coefficient including n^-1/2.
Cauchy on factorizations and tau_4(n)<=prod_i tau_4(v_i) show
that the square mass in any product range is bounded by the
corresponding sum of prod_i f(v_i)/v_i. Thus for 0<=s<=.10,
  sum_{n>=A^(2-s)} |c(n)|^2 << poly(B) (s+J/L)^4.                 (3)
Indeed in this range each v_i is within ratio A^s L^3 of its
upper bound U_i/m_i, by (1), and the lower endpoints exceed A^.2
for sufficiently small gamma. The full square mass is O(poly(B)).
Also the square mass of n with a prime factor <=A^(g/J) is
O_g(poly(B)/J^2) for any fixed g>0, by (6) of VaughanJointSieve
or by the same Euler product with one marked prime factor.

## 2. Quantitative sieve constants

Use normalized measure dmu/A of SharpTranslateFourth. For
A^1.8<=X=A^(2-s) and 100 J/L<=s<=.2, SharpPrimeModulusSieve
bounds the normalized squared norm by
                       O(J/s) sum |c(n)|^2.                       (4)
Indeed the long lattice coordinate has length U>>A^(s/2),
and Brun--Titchmarsh uses log U>>sL; the exceptional single
line and the O(L) primes dividing the coefficient fit this bound.

If J^(-1)<=s<=.2 and n is supported in [X A^(-s/4),X], the
normalized bound improves to
                       O(1/s) sum |c(n)|^2                       (5)
on integers with no prime factor below A^(g/J), with g a sufficiently
large fixed constant. Here are details of uniformity in the proof
of SharpRoughPrimeSieve. Its good density costs 1/s in place
of a fixed constant by the same long-coordinate estimate.
Its bad density costs J/s. Its sections 4-5 incur at most
exp(C J/g) divisor losses for an ABSOLUTE C, since the number
of prime factors of any integer <=A^3 above A^(g/J) is <=3J/g.
In the hyperbolic version of (5) there take sigma=s/3 and
B_sieve=A^min(g/(2J),sigma/10). Its main term costs O(J/L)
instead of O(1/L). To justify the off-diagonal tails uniformly,
use fixed Gevrey-2 doubled partitions and cutoffs with logarithmic
derivatives bounded by C^(j+1)(j!)^2; the two endpoints of the
long log cutoff can be made with translates of fixed profiles.
The proof by integration by parts in section 3 there has ratio
O(A^(-4sigma/5)); section 5 Mellin truncation has O(A^(-s/8)).
For order j=ceil(C0 J) both beat any prescribed fixed power of A
by taking C0 sufficiently large. Differentiation constants are
at most exp(O(j log(2j)))=A^o(1): on a doubled interval the
ordinary jth derivative of x^(-1+it) costs at most
x^(-1-j)(j+1+|t|)^j; for the Mellin tail the derivatives in
log x of e(beta x) are bounded by (Cj)^j(1+|beta|x)^j.
The polynomial overheads in those proofs have fixed exponents.
Consequently the extra bad cost relative to 1/s is at most
exp(C J/g) J^4/L, bounded on taking g large. No split into
O(1/s) power intervals is used in (5).

## 3. Combining the layers

For n>=A^(2-100J/L) use the ordinary multiplicative large sieve
with normalized cost O(L(1+X/A^2))=O(L^4) on X=A^2 L^3.
Equation (3) alone at this endpoint gives O(J^4), so we spell out
a necessary refinement. Split instead at A^2 and use intervals
 (A^2 L^3 exp(-j-1), A^2 L^3 exp(-j)]   for 0<=j<=ceil(3 log L).
On each, every v_i is within exp(j+1) of its upper bound; by
(2) the square mass is O(poly(B)(1+j)^4/L^4). The normalized
norm, not its square, is therefore
       << poly(B) (1+j)^2 (exp(-j/2)+L^(-3/2)).
The sum is bounded. On the part below A^2 down to A^(2-100J/L)
use (3) and ordinary cost O(L), also sufficient.

Continue downwards in layers [A^(2-1.2s),A^(2-s)), starting at
s=100J/L and multiplying s by 1.2 up to the first s>=.05.
For s<1/J the norm per layer by (3),(4) is O(poly(B) sqrt(J) s^1.5),
summable geometrically. For s>=1/J, (5) and (3) cost O(poly(B) s^1.5)
in norm for the rough part. The other part costs
O(poly(B)/sqrt(J s)) by the small-prime mass and (4), summable
from the lower endpoint. The remaining short length is covered
by the fixed-margin argument of VaughanJointSieve. Minkowski and
the original Fourier and m summations prove the claim.

## 4. Insertion into the five-slot branch

In the exceptional range of SharpThreeBin, choose the four
indicated slots together in one bin. In the other two bins put
two of these four slots each, one copy of the fifth in each bin,
and one copy of each remaining slot in each. For sufficiently
small fixed epsilon the latter lengths have exponent at most
 3(.5+2 epsilon) + 1/6 + 11 epsilon + o(1) < 1.8
in base A. Use ordinary fixed-margin joint bounds on those direct
products. Each bin has weight 1/2; every slot is counted twice.
The same translate fourth moment, Mellin cost and aggregate
conclusion as SharpThreeBin follow on this component. The cut
can be made on any fixed four slots by imposing U_i directly
before character separation; no summation over a growing number
of choices of U_i is asserted.


## 5. An actual four-slot product cutoff, without choosing boxes

There is a second useful version. In the same five-slot regime pick
four specified slots and denote by D their ORIGINAL product (before
extracting the correction m_i of VaughanJointSieve). Let G be the
product of all other slots including the fifth. We can estimate the
whole component
                           D<=A^2 L                              (7)
without four separate upper bounds. Unlike (1) this imposes a
single sharp cut on the actual product, not a collection of
rectangular pieces. The fifth slot is important.

Use the same direct expansions and the frozen F(DG/N), first
partitioning x=DG/N into smooth doubled intervals x~2^(-j), j>=0
with bounded overlap, j<=O(J) by support. The Mellin cost on
each such interval is O(2^(-j/2) J), by the same integration by
parts as for the original F on the half line. For j>=3 the
normalized cutoffs have uniformly bounded derivatives in the
doubled coordinate: w0(1-x) is then constant and the lower
transition in w0(x) has bounded logarithmic derivatives. Only
boundedly many intervals encounter the reflected transition.

At each fixed tuple of m_i keep a hard product interval on D,
and impose the redundant interval on G forced by x~2^(-j)
BEFORE removing F by Mellin. These restrictions are independent
within the two groups. The new polynomial variables are D divided
by the product of the first four m_i and G divided by the rest.
Every reciprocal frequency parameter has the original polynomial
cost. On a D interval of logarithmic width W>=1, both groups now
have logarithmic width O(W), and their normalized squared masses
are O(poly(B) W/L) each for W<=L, by (2) with the corresponding
fixed divisor order, Cauchy on factorizations and the following
simple observation. Freeze all slots other than one large free
slot in the group. Its range lies in an interval of length O(W)
in log, and it remains above A^.2 even after dividing by m_i.
Sum out the other slots by their full harmonic bounds. For the
square of the G polynomial, use two independent copies of this
constraint, so the squared coefficient mass is O(poly(B)(W/L)^2).
The length of that square is less than A^1.8 by the five-slot
assumptions.

The fixed-margin prime-sieve estimate for that square costs no
extra J even relative to this small mass BOUND. Indeed we also
have the small-prime mass O(poly(B)(W/L)^2/J^2). In one marked
slot divide out an exact power q^v with q<=A^(g/J); its summed
harmonic cost is O(poly(B)/J^2) as in section 1. If this is the
large slot used to impose width, apply (2) after removing q^v;
choose the lower threshold A^.2 there, using the original
v_i>=A^.4. Terms q^v>A^.1 are negligible by geometric summation
(for large A then v>=2; inserting (q^v)^(.2) still has convergent
sum over primes and powers). This proves the claim. Thus by
Holder with exponents 2,4,4 for the D polynomial, G polynomial
and T respectively, relative to the standard scale and apart
from the Mellin cost, we pay
    O(poly(B) sqrt(W/L) * normalized L2 norm of D).                  (8)
Use the fourth-moment convention of SharpThreeBin in its narrow
transition region.

For A^2<D<=A^2 L split at consecutive A^2 L exp(-i), with i
nonnegative, retaining only the appropriate disjoint intervals.
Then W=1 and ordinary large sieve gives D norm
 O(poly(B) sqrt(1+L exp(-i))).
The sum in (8) is bounded. For A^(2-100J/L)<D<=A^2 use one
interval W=100J and the ordinary sieve, giving total O(poly(B)
J/sqrt(L)). Below this use disjoint layers as in section 3
with W<=C s L. In (4),(5) it is harmless that the polynomial
index is D divided by a fixed integer m=prod_{i<=4} m_i. Indeed
one can instead put the original D as index by multiplying by
chi(m) whenever p does not divide m. To avoid creating small
prime factors, apply the sieve to D/m directly with upper length
X=A^(2-s)/m, and parameter s'=s+log_A m. Its support is then
within [X A^(-s'/4), X]. Here s'<=.2 since the correction
exponents are sufficiently small. For s<1/J the unrestricted
estimate (4) gives D norm O(poly(B) sqrt(J)); for s>=1/J the
rough estimate (5) plus (4) on the small-prime part gives
O(poly(B)). The same small-prime proof with a single copy of
the width constraint was used here. The resulting sums of
sqrt(J s) below 1/J and sqrt(s) above it are each bounded.
The final fixed-margin range needs no width gain. Summing the
Mellin costs and correction vectors proves (7).

For the complementary condition D>A^2 L this particular argument
has no sufficient estimate. Restrictions coupling several
different four-slot choices are not inserted in (7).


## 6. Smooth union over all five choices

A useful extension does not add the overlapping sharp estimates.
Let D_i be the product of all five specified original free slots
except the i-th, and z_i=log(A^2/D_i). For fixed 0<=b<=1 smooth
nondecreasing, b(x)=0 for x<=-1 and b(x)=1 for x>=0, we may bound
the component weighted by
                    1 - prod_{i=1}^5 (1-b(z_i)).                   (9)
Thus the remaining signed expression is supported where ALL five
D_i>A^2. Its weight is still the product of the five complementary
masks. This is not an estimate for an arbitrary restriction of
the union.

For t>=1 put P_t=prod_i (1-b(z_i/t-2)); the individual b factor
is zero through t and one from 2t onwards. Telescope (9) as
 P_1-prod_i(1-b(z_i)),  P_(2t)-P_t for t=1,2,4,...,
ending when P_(2t)=1 identically (t>>L). Each difference of products
is a sum of five terms with ONE distinguished factor supported on
-1<=z_i<=2 for the initial difference, or t<=z_i<=4t for the
regular differences. The other four factors are one-sided smooth
steps with transition length comparable to t (initially 1).
On their actual domains |z_k|<=C L each such step has a separable
Fourier expansion of absolute cost O(1+log(2+L/t)): multiply by
a smooth cutoff on [-2CL,2CL] equal to one on the domain and
use the L1 bounds of order O(L), O(1), O(1/t) for the function,
first and second derivatives. Integration over frequencies split
at 1/L and 1/t gives the assertion. These Fourier modes are unit
twists of individual original factors, even when a correction m_k
has been removed. The distinguished factor is a bounded function
of D_i alone, so it stays inside that product polynomial. All
support and norm inequalities for the distinguished calculation
are unchanged.

Here we record quantitative details near the lower end of t.
In (5) lower the permissible margin to s>=J^(-20). The same proof
works with j=ceil(C0 J^20) integrations and inverse sieve logarithm
O(J^20/L); any additional fixed powers of J in the exceptional
cost are absorbed by exp(C J/g)/L. In the small-prime estimate use
the WIDTH version from section 5: for a band of relative log
width s the small-prime mass is O(poly(B) s/J^2), not just
O(poly(B)/J^2). Thus even when s>=J^(-20) is very small, (4)
costs O(poly(B)/J) on this part after normalization, provided
s>=100 J/L, which is automatic for large A here.

For a regular difference write s=t/L and take t<=.01 L. Use
section 5 with W=O(t). Subdivide [t,4t] into a bounded number
of intervals with upper endpoint at most 1.2 times the lower
endpoint, as required for (5). Each group keeps its redundant
hard cutoff; the Mellin treatment of DG/N is unchanged. Before
the four step costs, (8) gives a bound, up to the same polynomial,
of
   sqrt(s)          for s>=J^(-20),
   sqrt(J s)        for 100 J/L<=s<J^(-20),
   sqrt(L) s        for 1/L<=s<100 J/L.
The last line uses the ordinary large sieve and both width gains.
It applies also to the initial difference with s=1/L and length
at most e A^2. After multiplication by O((1+log(2+1/s))^4), the
first line remains geometrically summable with a polynomial in
the dyadic index. The second sums to O(J^(4+.5-10)), and the
third to O(J^5/sqrt(L)). For t>.01 L only boundedly many fixed
margin ranges remain and the Fourier costs are bounded. This
proves (9) with precisely the original aggregate loss.


## 7. Full union to a loglog factor from (7)

As also suggested by the monitor, one can replace A^2 in (9)
by A^2 L^c for any fixed c<1. In fact take
                     X0=A^2 L/J^8 .
Use z_i=log(X0/D_i) throughout section 6. For t>=1000 J in the
small-s ranges the available margin s is still comparable to t/L;
the 1.2-ratio divisions can be made on the ACTUAL gaps
log(A^2/D_i), changing their number by at most a fixed factor.
For t<1000 J the ordinary large sieve for the distinguished
polynomial costs in squared norm
   O(poly(B) t (1+L exp(-t)/J^8)),
by width W=O(t) and length D_i<=X0 exp(-t).
For the initial difference use t=1 and replace exp(-t) by e.
The fifth-slot factor in (8) still contributes sqrt(t/L).
Including the four Fourier costs, this is bounded in norm by
   O(poly(B) (J^4 t/sqrt(L) + t exp(-t/2)))
with the initial term adjusted by a bounded factor. The sum over
these dyadic t is O(poly(B)). Hence the entire smooth union (9)
continues to hold with X0. The unresolved weighted support obeys
 D_i>X0 for every i, so N>=prod_{i=1}^5 n_i>X0^(5/4)
by multiplying the five inequalities and using the frozen support.
In particular the exceptional branch has disappeared whenever
A>=N^(.4) J^4/sqrt(L). This last statement is a condition on A
itself, not a conclusion for all A below the critical scale at
h=.2.


## 8. The entire seam around h=1/5

In the setting of SharpThreeBin, SharpRoughWhole and section 7,
all exceptional shapes in fact fit in the aggregate for
              .19<=h,  H<=N^(.2) L^(6-epsilon0)                   (10)
for any fixed 0<epsilon0<1. Here L,J can equivalently be computed
at N, up to constants. In this statement take A<=sqrt(M)/J,
M=N/H as before. We only need the critical window
 sqrt(M)/L^C < A <= sqrt(M)/J
for fixed sufficiently large C. This result uses the FULL shell
budget O(N log^2 N) and is not a uniform O(N log N) per box.

On the surviving support of section 7 we must have
  A<N^.4 J^4/sqrt(L) and hence H>N^.2 L^(-C1)
for a fixed C1. Thus only O_C(J) doubled H and O_C(J) critical
A per H remain. Throughout them A=N^.4 L^O(1), X0=N^.8 L^O(1)
where the O(1) allows either sign. Since D_i>X0 and n_i D_i<=N,
every one of the five large original slots satisfies
  n_i<=N^.2 L^C2,     n_i>=N^.2 L^(-C3)
for fixed constants. The lower bound follows from any D_j
containing n_i and the other three upper bounds. Partition the
five slots into doubled intervals, O_C(J^5) choices in all.
Within a nonempty box choose the four smallest lower endpoints.
Their product is at most N^.8, since the product of all five
lower endpoints is at most N. Their actual product D is then
at most 16 N^.8.

Remove the remaining smooth masks of section 7 by the separable
Fourier expansion at total cost O(J^5); these are masks of the
ORIGINAL slots. As in section 5 use Holder on D,G,T with exponents
2,4,4 after Mellin separation. The D coefficient square mass
is O(poly(B) L^(-4)) by (2) on each doubled slot. Its normalized
norm by ordinary large sieve is therefore
    O(poly(B) L^(-3/2) (1+N^.4/A)).
The G fourth norm costs O(poly(B) L^(-1/2)) by the two separate
doubled fifth-slot constraints, the fixed length margin and the
small-prime argument in section 5. The bound for T is O(sqrt(H))
if H>=N^.2, since H>=sqrt(A); if H<N^.2 it is at worst
O(sqrt(H) L^(1/4)) by SharpTranslateFourth. There is no variable
number of narrow Fourier profiles in this computation: the
doubled-slot indicators are kept directly on the direct variables.

Including the single original logarithm and Mellin cost, the
contribution per box divided by N L is bounded by
  O(J^6 L^(-2) (A/sqrt(M)+sqrt(H/N^.2)) C_T),
where C_T=1 for H>=N^.2 and C_T=L^(1/4) otherwise.
This is O(J^6 L^(1-epsilon0/2)) on (10). Even summing O_C(J^7)
boxes therefore costs O(N L^2). Together with the already
summable part of section 7 and the nonexceptional estimates
of SharpThreeBin this proves (10). The power gap between
N^.2 L^(6-epsilon0) and N^.25 is not removed by this argument.


## 9. Quantitative version for the weak slots of VaughanThinEnergy

Here delta is the width and weak sieve parameter in VaughanThinEnergy,
not the length margin. Suppose its product polynomial B has length
<=A^(2-s) with 100J/L<=s<=.1. Write E for the stated upper bound
on its coefficient square mass in that note, including polynomial
dependence on the Mellin parameters V and all outside scalars.
For s>=J^(-20) and delta>=C0/J we have
       integral |B|^2 dmu/A
             << poly(V) E (1+1/(J delta^2))/s.                     (11)
Constants can depend on the fixed comparability of log N and log A,
the fixed slot data and the lower bound on the weak scales divided
by delta. In particular if s is comparable to delta, this costs
O(delta^(-2)) relative to E, and O(delta^(-1)) for delta>=J^(-1/2).
For smaller delta the unconditional (4) costs O(J/s), hence
O(delta^(-2)) as well when delta<=C0/J and s comparable to delta.
The same result applies with any extra pointwise restriction on
the product index, since the upper bound E uses absolute coefficients.

Proof. On the rough set with primes >A^(g/J) sum (5) over power
layers of margins s,1.2s,1.2^2 s,... up to .1, followed by the
fixed-margin rough estimate. The geometric sum of the square-root
costs is O(1/sqrt(s)); no extra number of layers is paid.

On its complement the absolute square mass is at most
              poly(V) E/(J delta)^2 .
To see this, expand into two tuples of slots having the same
product, and remove ALL powers of a marked prime q<=A^(g/J)
from both tuples. If its total exponent on each side is v>=1
the harmonic factor is q^(-v), with at most (v+1)^(2k) allocations
for k slots. In each tuple at least one occupied slot costs
O(V log(q)/(delta L)), and all other local factors are bounded
by fixed constants. This uses C0 large enough that q is below
all weak cutoffs. For q^v<=N^(c/2) with c the lower positive
exponent of the narrow slots, the remaining slots meet exactly
the same hypotheses, with translated intervals and lower exponent
c/2. Spectator slots need no lower bound. The two copies may have
different translations; the proof by row and column constraints
allows this, or one may use Cauchy on the two product coefficient
vectors and apply the original bound separately. Dropping the
coprimality to q after taking absolute majorants can only enlarge
this remaining sum. Summing over q,v costs O(poly(V)/(J delta)^2)
by Chebyshev and convergence of the higher powers. Larger q^v
are negligible: all then have v>=2, and inserting (q^v)^(.2)
leaves summable tails. The crude remaining tuple mass is at most
a fixed power of log N by the fixed-slot divisor majorants.
Apply (4) to this small-prime portion to obtain (11).

