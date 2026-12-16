# Subpower common-factor cutoff on the actual mirror

Paper refinement under ordinary RH. Write L=ceil(log(2X)),
l=log L, j=log l. There is an absolute A>0 such that with

                 H0=exp(A L/j),    E=exp(L/l^.25),

the following conclusions hold for all sufficiently large X.

1. In SharpMirrorOperator replace G>=X^delta,T>=X^delta by
   G>=H0, T>=sqrt(H0), retaining the original hard interval
   cuts there (any fixed number of the stated basic cuts).
   The total is O(X/E). This applies also with the original
   fixed b_q instead of the averaged version.

2. With the global smooth choice of SharpMirrorSmoothGlobal and
   the whole-triangle low-edge adjustment of MirrorLowEdge,
   the remaining mixed and large-large terms in BlueMirrorAssembly
   can therefore be restricted to G<H0 at cost O(X L^2).
   Here use the corresponding smooth partition in g; no sharp
   cut across a low-frequency g bin is intended.

This is strictly below every fixed positive power of X as X grows.
It is not a bound for G=1, and the numerical threshold need not
be small at computational scales. This proof tracks all varying
constants; merely substituting a variable delta in a power-saving
theorem would not prove the result.

## 1. A quantitative RH bound with no ineffective losses

Use sigma=1/2+e0, e0=1/sqrt(l). On this line for all |t|<=X^B,
B fixed, both zeta and its reciprocal have size at most
                    exp(O_B(L/sqrt(l))).                        (1)
In fact for |t|>=4 use the analytic log zeta in the disk about
2+it of radius 3/2-e0/4; no zero by RH and no pole. The branch
is chosen from the absolutely convergent Euler product at the
center. On the outer disk the real part is O(log(2+|t|)), by
the elementary polynomial growth bound from one Euler summation
on Re s>=1/2 (take the truncation at ceil(2+|t|)).
Borel-Caratheodory bounds the modulus of the logarithm by
O(e0^(-1) log(2+|t|)) at radius 3/2-e0/2. At radius 1/2 the
Euler product bounds it by O(1). Three circles at intermediate
radius 3/2-e0 gives
  |log zeta(sigma+it)|
    << 1+(C e0^(-1) log(2+|t|))^(1-c e0)
for an absolute c>0, since the logarithmic gap ratio is at
least c e0. At polynomial heights this is O_B(L/sqrt(l)).
At bounded heights use the absence of poles near this compact
piece of the critical line and isolate any finitely many zeros
by their finite orders; their log losses are O(log(1/e0)).
The same proof treats all larger real parts up to 2 for
the reciprocal, and for zeta away from its pole. At larger
heights retain the above explicit bound; for example at
|t|>=X^B it implies at most (2+|t|)^.01 for large X.
The absolute exponent .01 can be decreased as needed.

We record all other arithmetic losses used below. For n<=X^B,
 log tau(n)<<_B L/l: separate primes below sqrt(L), each
contributing O(log L) to the log, and use sum_{p>=sqrt L} v_p(n)
<<L/l. Also sum_{p|n} p^(-sigma)<<_B sqrt(L) by ordering the
O_B(L) primes. In an absolutely convergent product with terms
1+O(p^(-2 sigma)+p^(-sigma-1/2)), the logarithm is O(1/e0)
even by comparison to all integers. These estimates account for
the coefficients in SharpMirrorOperator (4), and the numerator
divisibility expansion in SharpMirrorTriple (5), at this actual
sigma. Indeed the bounds for the finitely many exceptional small
primes are absolute since p^(-sigma)<=p^(-1/2); all other
geometric expansions have uniform constants. A fixed number of
these losses, polynomial powers of L, and scale factors X^(C e0)
are absorbed by
                    D0=exp(O_B(L/sqrt(l))).                      (2)

## 2. Reciprocal derivative test with growing order

Use a fixed polynomial bound X^B for all Mellin translations
in SharpMirrorOperator, increasing B once if necessary. Such a
fixed bound follows from the step separation on gaps between
rational monomials of fixed degree, with any sufficiently large
fixed integrations by parts. Choose A>10^5 (B+10).
Suppose a real phase on an interval of integers n~M is
                f(n)=a/n + beta log n,
with M>=H0^.25, M<=X^B, |a|/M>=H0^.4, and
Q0=max(|a|/M,|beta|)<=X^B. The sum of exp(i f(n)) on ANY
subinterval has absolute value at most
                       M exp(-L/l^.15).                          (3)
Here and in this section all asserted asymptotic inequalities
apply for sufficiently large X depending only on the fixed B,A.

Set k=floor(j/16), and choose p=k or k+1 on a bounded number
of subintervals. Indeed f^(p) is, up to sign,
 (p-1)! n^(-p) (p a/n-beta).
At each point at least one of the two linear expressions has
absolute value >=c Q0/k: if |a|/M<<Q0/k with sufficiently small
constant both are large, otherwise use their difference. Split
at the constant number of associated threshold crossings. The
chosen derivative has constant sign and size between
 exp(+-O(k log k)) Q0 M^(-p)
on each of these intervals. Put r=p-2, E0=min(sqrt(Q0),sqrt(M)),
and R=floor(M (E0/Q0)^(1/r)). We have M^.5<=R<=M/2 by the
choice of A and the lower bounds on Q0,M. Difference r times
with all shifts 1<=h_i<=R, always on intersection intervals.
The second derivative of the resulting phase has fixed sign
and size Q0 h_1...h_r M^(-p) up to exp(+-O(k log k)), by
integrating f^(p) on the shift rectangle. The second derivative
test, normalized by M, then averaged over the shifts, costs
     exp(O(k log k)) (sqrt(E0)/M + 1/sqrt(E0)).
Here one uses sum_{h<=R} h^(-1/2)<=2 sqrt(R) and the factor
lost to flooring R is at most 2^r. This derivative test itself
has at worst polynomial dependence on the upper/lower derivative
ratio, as seen from the elementary first-derivative partition
at the end of BlueMirrorG. The iterated shift inequality thus
bounds the original normalized sum to power 2^r by
 exp(O(2^r+k log k)) (1/R + sqrt(E0)/M + 1/sqrt(E0)).
For clarity the one-step inequality has an absolute constant:
square the sum divided by M, bound by C/R plus C times the
average normalized correlation, and iterate by Jensen. Its
constant grows at most exponentially in 2^r, independently of
interval endpoints. The parenthesis is <=exp(-c A L/j).
As 2^r<=l^.05, taking the root proves (3) with room to spare.

## 3. Apply to the common-factor kernel

Use exactly the separated coefficients and the Plancherel
pairing in SharpMirrorOperator sections 1-3. The former
subpower factors there can all be replaced by (2).
In the truncation of |tau'|,|omega'| use T times L^C2 for
a rectangle when applying the L2 estimates, but retain the
complement by summing rapidly decaying outer rectangles, not
by claiming errors smaller than a power from a fixed log cutoff.
Here is a precise implementation avoiding that issue. Split
into dyadic squares by max(|tau'|,|omega'|)/T. Beyond a fixed
large constant, either |tau'+omega'| or |omega'| is comparable
to that maximum. In the second case integrate the y transform
by parts K times BEFORE separating the bilinear pairing, leaving
(T/omega')^K and the fixed derivatives of the common symbol.
In the first case, integrate by parts K times in x against
exp(i(tau'+omega')x), differentiating the carrier as well.
Divide by T^K; the result is still the same carrier times a
symbol of fixed polylog variation in x. The factor
( T/(tau'+omega'))^K can be inserted using a smooth cutoff
in the sum frequency with Fourier L1 at most C_K 2^(-mK)
on scale 2^m T, since the support stays away from zero.
Such a factor translates the inverse kernel and does not
increase its sup norm except by this L1 cost.
To avoid any nonrectangular split, first use disjoint dyadic
rectangles in the two variables: when |omega'| is within a
factor 8 of the larger scale use y, otherwise use x and the
smooth sum cutoff equal to one on the rectangle. The smaller
variable can run over the entire remaining inner interval.
Only O(1) such rectangles are needed per outer scale. The mean
square bounds for the two numerator polynomials lose at most
O(2^m) combined on this enlarged domain; K=6 suffices for
summation, including the very large heights of section 1.
More precisely enlarge the polynomial height cutoff here to X^(B+2)
with B>=2 bounding the separated translations. At larger heights
|tau|^.01 << (1+|tau'|/T)^.02 since |tau'| is then comparable
to |tau| and T<<X. The analogous assertion holds in omega and
for the linear combinations in section 4 with their largest
normalized coordinate. The same disk argument (1) holds with
B+2 in place of B, and no fixed power of X is charged.
All translations of the arithmetic frequencies from geometric
expansions are unimodular factors. This gives exactly the scale
T sqrt(Y1 Y2/(d1 d2)) of SharpMirrorOperator up to (2).
Equivalently one may first use polynomial truncations and
then pass to the limit by these absolutely summable estimates.

In (5) there denote the divisibility index by l0 to distinguish
it from log L. If l0>H0^.1 the trivial estimate O(G/l0)
already saves H0^.025 after extracting l0^(-3/4). Otherwise
write g=l0 n; zero terms can be dropped, and n carries
mu(n)^2 with coprimality to l0 m1 m2. Put N0=G/l0.
As in BlueMirrorRepeat section 2 open squarefreeness by b^2
and coprimality by c|l0 m1 m2. The progressions with
step w=lcm(b^2,c)>N0^.5 cost at most
       O(tau(l0 m1 m2) N0^.75)
trivially. On each remaining progression apply (3) at
M=N0/w>=H0^.45 (up to harmless constants); the reciprocal
parameter is comparable to T>=sqrt(H0) and the logarithmic
twist is bounded by the fixed X^B. The amplitude has bounded
polylog variation, including the differentiated and translated
symbols above. Sum 1/w<=1/b^2 then the divisor factor.
The kernel bound is therefore
       << G l0^(-3/4) exp(-.5 L/l^.15)
uniformly, including throughout the outer rectangles. Restoring
the two norms, (4) of SharpMirrorOperator and its section 4
normalization costs only (2). This proves assertion 1, with a
stronger margin than E. The fixed polynomial exponents in the
step cutoffs and the fixed derivative orders are independent
of X. For any fixed larger collection of allowed cuts one
may choose A depending on their degrees.

## 4. Low frequencies and the sharp edge

For mixed q<=sqrt(XL), T>>sqrt(X/L) already. At G>=H0 and
T<sqrt(H0) on the large-large side with P>8, apply the actual
three-line argument of SharpMirrorTriple section 5, not its
fixed-margin statement alone. Its estimate is
                      X D0 sqrt(T/G).
Indeed (1)-(2) apply to all three lines, the numerator sum uses
only a fixed-divisor moment and elementary mean square, and
the weighted L2 calculation (4) there absorbs polynomially high
tails using fixed extra derivatives. On heights beyond X^B the
.01 bound above is absorbed by those derivative weights: split
by the normalized Fourier coordinates, whose linear combinations
times at most O(X) give the original heights up to the polynomial
translations. The residue bound there remains negligible for
T>=L^B1 with B1 a sufficiently large fixed absolute constant,
as arranged by the whole-triangle cutoff of MirrorLowEdge.
Thus sqrt(T/G)<=H0^(-1/4) pays (2) and E. Finally for P<=8
one has U,V<<T and G>>X/T^2. Here T<sqrt(H0)=X^o(1);
the exact edge proof of MirrorLowEdge applies without change,
e.g. with a fixed small power margin since G>>X^.9 and T<X^.01
eventually. It costs O(X L^2) over the whole edge. This proves
assertion 2 without deleting a correlated subset of the low
frequency bins.
