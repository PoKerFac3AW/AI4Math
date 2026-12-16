# A simultaneous all-cofactor sieve for the mirror square past 4/7

Paper proof; ordinary RH, no pair conjecture. Retain the notation,
original b_q and physical taper of VaughanMirrorSquare. This is a
different route from summing the single-bin estimate of
VaughanMirrorCofactor. It does not apply to ALL q beyond 4/7.

Take 4/7<=θ<3/5 and fix
  0<η<min(.001,(3-5θ)/10),  b=2θ-1+η,  c=2-3θ-η.
For any interval I in (Q,T^θ], Q=sqrt(X L), we construct an explicit
set G within I such that

 (i) G includes EVERY squarefree q in I with ANY divisor of exponent
     in [b+η,c-η], exponents throughout being log_T;
 (ii) every q in G has a divisor of exponent in [b-η/2,c+η/2];
 (iii) its Hermitian energy in (3) of VaughanMirrorSquare is O(X L).
     In fact the full energy for I is the energy for I minus G,
     up to an additive O(X L), not just after taking square roots.

The set tests use no restriction on the number of PRIME FACTORS of
the cofactor OR of the selected divisor. Endpoints have fixed slack;
we prove an explicit containing mask, not an arbitrary submask.
On T>=X^.91 the new sector above T^(4/7-η) may be united with
the previous full 4/7-η sector, including the subtraction of
shallow lcm and the diagonal, as in section 5. All estimates are
simultaneous, not per size bin of the cofactor.

## 1. A disjoint, finite-type choice

Put ε=η/10 and partition exponents in [ε,1] into finitely many
half-open bins of width <=ε² (include the last endpoint).
Call primes below T^ε small. Write y(n) for the entire small-prime
part and n_big=n/y(n). Record the histogram h(n) of primes in the
bins. We use squarefree numbers, and the total histogram size is
<=1/ε. For a subhistogram r<=h put R(r)=sum r_j times the left
endpoint of bin j. The exponent of any corresponding choice of
primes is between R(r) and R(r)+ε.

For q in I put q in G if and only if at least one r satisfies
       R(r)<=c,       R(r)+log_T y(q)>=b.                         (1)
Fix the first such r in a predetermined order. For a given histogram
this is a finite disjoint interval test on y(q). If q has a divisor
as in (i), its large primes give a witness to (1). Conversely start
with those r primes and add the small ones in increasing order until
their own exponent first reaches max(0,b-R(r)); the overshoot is
<=ε. This gives (ii). In the complementary set F=I minus G, even
r=0 fails, so
       y(q)<T^b,      q_big> T^(.5-b) > T^(2θ-1+η).             (2)
Ignore nonsquarefree q in every mask since b_q=0 there.

## 2. The troublesome physical diagonal, without a masked RH claim

For a set S put C_S(n)=sum_{q in S} b_q c_q(n). First
       sum_n |a(n) C_I(n)|² << X L.                              (3)
Indeed use just the l=0 line of (4) in VaughanMirrorSquare. The
D=0 term is O(X L) by gcd expansion and (2) there. The D!=0
estimate there uses the interval Mertens proof (6), and costs
X^(s+o(1)) T^θ, still power saving. The initial replacements for
the diagonal alone cost X^o(1).

Next (3) holds for F. This part even allows arbitrary submasks
of the set in (2) with original |b_q|<<1/φ(q). Write q=P x,
P=q_big and x=y(q). Expand c_P(n)=sum_{d|P,d|n} d μ(P/d).
For fixed P let
                 B_P(n)=sum_{x:P x in F} b_(P x) c_x(n).
At any n<=3X the number of possible d|n made of primes >=T^ε is
O_η(1), since T^θ>Q. For fixed d, sum over P=d r. Cauchy with
weights 1/r costs O_η(1), because r consists of boundedly many
large primes and sum_{T^ε<=p<=T} 1/p=O_η(1). Thus the left side
for F is at most a constant times
          sum_P sum_{d|P} d² (P/d) sum_{m<=3X/d} |B_P(d m)|².
As (d,x)=1 we have c_x(d m)=c_x(m). The reduced fractions for
x<=T^θ/P are (T^θ/P)^(-2)-separated on the circle. The classical
additive large sieve therefore gives
   sum_{m<=3X/d} |B_P(d m)|²
     << (X/d+(T^θ/P)²) sum_{x:P x in F} φ(x)|b_(P x)|²
     << (X/d) sum_{x:P x in F} φ(x)|b_(P x)|²,
by (2), since d<=P and T<=X. For avoidance of any endpoint issue,
the same inequality follows by majorizing the m interval by a
nonnegative translated squared sinc of scale C X/d, whose Fourier
support is narrower than the spacing, then applying Poisson.
Now d²(P/d)/d=P, the number of d|P is bounded, and P/φ(P)
is bounded. This proves (3) for F by
           sum_{q<=T^θ} φ(q)|b_q|² << L.
Subtract to obtain (3) for G too. In particular no cancellation
of μ over a restricted prime shape was assumed.

For any two of these three masks the entire l=0 line costs O(X L)
by (3) and Cauchy. The D=0 axis and its intersection with l=0
each separately cost O(X L) by (2),(5) of VaughanMirrorSquare,
using the corresponding masked b_v on each side. The total cost of
the axes is therefore O(X L). The freezing error for the full
energy is still O(X^o(1) H²) since H=X/T<X^(1/6).

## 3. Selecting a factor AFTER dividing out g and m

We handle l D!=0 of (4), with G on the first side and any of
I,F,G on the second. Use the Fourier separation of that note,
i~I0, j~J, u=|l D|<=U=C X^(2s) I0 J/T, where s>0 is sufficiently
small in terms of η and C is absolute. Ignore empty U<1. Fix g.
Open the first coefficient as in VaughanMirrorFourSevenths:
q=g m i, and after removing harmonic factors 1/(m n) one has
   μ(i) 1_{(i,g m n)=1} 1_{g m i in G} log_+(3X/(g m i n))
apart from constants of modulus <=1, where n is the inner
harmonic variable. Fix m,n; require g m squarefree. The outer
cost is polylogarithmic. The second coefficient needs no opening.

Fix the histogram of q and its witness r. On i take
 r'_j=max(0,r_j-h_j(g m)),     R'=R(r'),
 f=log_T(g m),                 a=max(0,b-f-R').
The lost lower endpoints total at most log_T((g m)_big).
Consequently (1) implies log_T y(i)>=a. From i choose r' large
primes by bins and the shortest initial segment of its increasing
small primes with product >=T^a (empty for a=0). Call their
product v and put w=i/v. Then
         b-f <= log_T v <= c+2ε.                                 (4)
The volume loss f in the lower bound is harmless, since
       I0 <= T^θ/(g m),   J<=T^θ,    U << X^(2s) T^(2θ-1-f).
In particular v is nonempty on nonzero blocks. The upper bound
in (4) does NOT suffer from this removal. Distinct choices of
large primes have constant multiplicity prod_j binom(h_j(i),r'_j);
divide by that number.

Here are details ensuring separate v and w weights. Impose their
individual histograms, squarefreeness and coprimalities to g m n,
and the individual greedy conditions
        y(v)>=T^a,  y(v)/Pmax(y(v))<T^a   if a>0,
or y(v)=1 if a=0. Require Pmax(y(v))<Pmin(y(w)), with empty
endpoints 1 and infinity. This separates the small primes uniquely.
For the large primes color each prime independently red/blue
with equal probabilities, imposing red for v, blue for w.
A common large prime is then impossible. Averaging and multiplying
by 2^(sum h_j(i)) restores exactly the allowed terms. The number
of colors to normalize is bounded independently of X. Thus μ(i)
is exactly μ(v) μ(w) on this support.

All remaining joint cutoffs cost at most log powers in separation.
In detail i=v w and y(i)=y(v)y(w) have interval conditions from
the dyadic block, I, (1) and earlier failed witnesses. Membership
of an integer product <=X^C in any interval is separated by
ordinary truncated Perron at half-integers with polynomial height
X^A, real part 1/log X, and error O(X^(-100)) on taking A large.
The same applies to Pmax<Pmin via Pmax+1/2<Pmin and a finite
sentinel, since distinct values are integers. Each integral has
absolute mass O(log X) after the bounded real twists. A BV factor
log_+ on v w and the separated harmonic mode in i/I0 are handled
by partial summation in those interval tests, with the extra
variation of the harmonic absorbed as in VaughanMirrorFourSevenths.
This preserves independent divisor-bounded coefficients (up to
log powers) on v and w. Dyadic subdivision of their lengths is
also permissible. No sum over a moving boundary prime is charged.

## 4. One-sided dispersion on the full mask

Use the Deshouillers–Iwaniec bound as stated in Bettin, Chandee
and Radziwill, Proposition 2, https://arxiv.org/pdf/1411.7764 p.6,
exactly with lengths J,W,U,V as in VaughanMirrorFourSevenths
section 2, where V,W are the lengths of v,w. Here V W is
comparable to I0. The relative bound is X^(s+o(1)) T^(-1/2)
times
   (J W)^(1/2) +
      ((U+V)² J W (J+V²) + (U+V) U V² W²)^(1/4).
By (4), U<<V, V²<<T^θ and
 J W << T^(2θ-f)/V << T^(1-η),
 (U+V)² J W (J+V²) << V T^(3θ) << T^(2-η+2ε),
 (U+V) U V² W² << X^(2s) V T^(4θ-1)
                      << X^(2s) T^(1+θ-η+2ε).
This saves a fixed power, also after allowing the prefactor X/g
and summing g with harmonic weight to get o(X). The bound (3)
and the two axes now give (iii) by expanding C_I=C_G+C_F.
This is a statement about the Hermitian energies and their mixed
term. It does not by itself bound the original nonconjugated
product of G with F.

## 5. Incorporation beside the previous square

For definiteness use T>=X^.91, I=(T^(4/7-η),T^θ], and the earlier
set (Q,T^(4/7-η)]. They are disjoint. Their union has O(X L)
energy by Cauchy, so the uncut reflected square of their sum is
controlled. An old distinguished-prime mask of VaughanMirrorFactored
can also be included without overlap by first excluding that mask
from G: once q is above T^(4/7-η), such a prime is >T^.36 and is
unique. For this optional variant record its bin using endpoints
T^.2,T^(.4-η0) of that old prime range (η0 is its own cutoff),
and whether the complementary product is <=T^(.2-η0). The latter
test is another integer-product cutoff on v,w after assigning
that unique prime, since its complement multiplies across the
two factors and the frozen g m. More explicitly one can subdivide
the bins also at exponent .36: the count above .36 is at most
one, so removing it from the product is an individual operation
on each factor. The l=0 bound for the intersection follows by
the same physical argument since P>=T^.36 in the intersection.
Alternatively simply omit this optional earlier mask.

The shallow lcm subtraction for the first two sets follows exactly
as in VaughanMirrorCofactor section 4. On any overlap with G and
lcm<=X L^.05 one has g>>X^.01/L^.05 and u,v>>X^.4/L³ for
q=g u,q'=g v since all q<=X^.6, one exceeds T^(4/7-η), the
other exceeds Q, and lcm>>X/L³. Each histogram restriction splits
over g,u or g,v on the coprime support. At fixed u,v the additional
tests on y(g)y(u) and y(g)y(v) impose intervals on y(g), hence
rectangles in (g,y(g)) handled by the two-coordinate interval
tree in that note. For the optional earlier mask, a distinguished
prime in g would force u or v <=T^.2, impossible; the tests on
its complement are therefore ordinary intervals in g. The same
argument covers exclusion of that mask. Thus the diagonal and
shallow corrections fit O(X L²) summed over these shells. There
is no residual multiplicity from the choice of divisor: it was
only used inside the proof of the uncut energy.

Examples: θ=.582, η=.0005 allows the full family
 q=x p_1 p_2, log_T p_1 in [.243,.244], log_T p_2 in [.329,.3295],
                              1<=x<=T^.008.
Here the minimum total is .572 and the maximum .5815; replacing
p_2 by two primes with exponents in [.1645,.16475] also works.
These are beyond the old interval, outside the distinguished
prime mask, and the entire x range is admitted at once, even
when x itself has unboundedly many prime factors. More closely
to the balanced boundary one can take θ=.57202 and η=.00001:
p_1 in exponent [.2838,.2839], p_2 in [.2856,.2857] and
x in [.0021,.0024] in exponent give totals [.5715,.5720].
The near-balanced inclusion has positive fixed width, not one
doubled bin. The *exact* equal pair at 2/7 with tiny extra
x is still problematic: for θ>4/7 the upper threshold is below
2/7, and the small factors alone need not reach b. Likewise
for equal 211 the one-digit plus x may not reach the lower
threshold. No estimate for that remaining gap is claimed.
