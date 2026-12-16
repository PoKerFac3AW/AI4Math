# Signed carrier with a genuine moving factor, up to 2a+b<5/3

Paper theorem in BlueMirrorAssembly with no change to X or K.
This is a complement to VaughanHarperTrueCross and
VaughanHarperFarCross (VFC). Let B0(T) be the current
whole-square endpoint of SharpMirrorCubicSquare. Take fixed

  0<a<=4/7<b<1,   m=a+b-1>=0,   2a+b<5/3.
  zmax=min(a,4-5a-2b),   0<eta<min(.001,(zmax-m)/10).

Choose q<=T^a on one interval with the single arithmetic mask
G below; choose q'>max(B0(T),sqrt(X L)), q'<=T^b with
arbitrary independent bounded coefficients. Then their true
signed contribution on a whole shell is O(X^(1-c)) for some
fixed c>0. This allows an arbitrary bounded multiplier of the
exact gcd including the indicator of 1, and any sharp lcm
interval or none. Thus both the original mixed and the
large-large cut are permitted after splitting at sqrt(X L).
All nonempty heights are included. Absolute summation over
the integrated contributions of different exact gcds is allowed.

G contains EVERY squarefree q having a divisor of exponent
log_T v in [m+3eta,zmax-3eta]. It only uses q having a
divisor in [m+eta,zmax-eta]. This is a bound on the actual
specified mask, NOT on all its subsets. Examples:
  a=.54, b=.58:   (m,zmax)=(.12,.14),
  a=.51, b=.64:   (m,zmax)=(.15,.17),
  a=.45, b=.75:   (m,zmax)=(.20,.25).
In the first example the mask includes all q with four
prime factors of exponents near .134 each, as well as
those with an appropriate divisor assembled entirely from
small primes. In the second example the shorter side can
include the full small-denominator scale when T>=X^.99
(subject to the mask). The true complete determinant window
is used without asking that a factor be prime. Across a
finite collection of such rectangles one can split the two
axes at all the endpoints and choose ONE witness rule per
cell not already included by the whole square, TrueCross or
VFC. No pair is required to pass multiple witness rules.

## 1. Choose a factor on q itself, before splitting off the gcd

Use the construction of VaughanMirrorAllCofactors sections 1,3.
Take delta=eta/10; call primes <T^delta small and record the
histogram of the larger primes in bins of exponent width
<=delta^2. Put y(q) equal to the product of small primes in q.
In increasing lexicographic order choose the first subhistogram
r of the large primes such that, with R(r) the sum of its
lower exponent endpoints,
  R(r)<=zmax-2eta,    R(r)+log_T y(q)>=m+2eta.
G is the set where such a choice exists. The total endpoint
error is <=delta. Any divisor in the asserted inner interval
gives a witness by taking its large primes. For a chosen r
select the required primes and add the shortest increasing
prefix of the small primes making their product at least
T^max(0,m+2eta-R(r)); this means the SMALL part alone must
reach this threshold, with the empty prefix if it equals 1.
The product v* of the chosen large primes and the prefix has
exponent in [m+2eta,zmax-eta], including the overshoot.
Write q=v* w*. All choices of large primes have the same
multiplicity, the product of the relevant binomial coefficients;
divide by it to count q exactly once.

The normalized first coefficient decomposes into products of
separate bounded-by-X^o(1) weights on v* and w* at subpower
total cost. For clarity, expand b_q by its original harmonic
sum on n with weight 1/n; coprimality to n separates. As in
AllCofactors, enforce squarefreeness separately, strict ordering
of the small primes between v* and w*, and color each large
prime independently red or blue with equal probabilities,
requiring red on v* and blue on w*. Averaging times 2 raised
to the total number of large primes (bounded in terms of delta)
enforces no shared large prime. The order test uses a finite
sentinel for the empty set. The greedy lower threshold and
the test with the last small prime removed are on v* alone.
Failed earlier witnesses are interval cuts on y(v*) y(w*).
All these product and ordering tests, the original q interval
and its dyadic bins, and the positive-part logarithm use the
same half-integer Perron or bounded-variation separation as in
AllCofactors section 3. Total cost is polylogarithmic, with
arbitrary polynomial accuracy. Keep the smooth kernel factors
inside the j sum; their variation there is unchanged.

## 2. Exact residues and both nonzero terms

On doubled q~A<=T^a, q'~B<=T^b use g,i,j,I,J in VFC section 1.
For g fixed split over d*=(v*,g), writing
   v*=d* v,   w*=(g/d*) w,   i=v w.
These are independent constant scalings of the separated
variables, and all residual coprimalities against fixed g can
be kept on their respective sides. In v~V,w~W bins with
V W comparable to I=A/g we have
   V >> T^(m+2eta)/g,     V << T^(zmax-eta).
The number of choices of d* is subpower. For the lift choices
d,e|g (distinct notation from d*) the inverse phase is
 e_(e0 v w)(M inv(d0 j))
as in VFC. The count of k,h pairs is bounded by
 Z<<X^(2s) A B/(T g)<=X^(2s) T^m/g
for sufficiently small fixed s. All support restrictions of
VFC hold: the denominators are distinct and K/min(I,J)=o(1)
by b<1. Nonempty bins ensure T is a fixed power of X.

Apply Cauchy jointly to w and j as in VaughanMirrorSignedFull
section 3; this removes the arbitrary second sequence and the
separated w coefficient. For v=p v1, v'=p v2, (v1,v2)=1,
the completed modulus and frequency now are
   Q0=e0 w p v1 v2,     D=M v2-M' v1.
Here p=(v,v') need not be prime. The zero-frequency count
is X^o(1) V Z: the implication k v'=k' v and h=h' follows
from H X^s K V << X^(2s) T^(m+a)=o(X) by 2a+b<5/3.
The tuple count is then the gcd average in VFC.

For D nonzero use its independence of BOTH w and p:
 (D,Q0)/Q0 <= (D,w)/w * (D,p)/p * (M,v1)/v1 * (M',v2)/v2.
Sum w,p first, then v1,v2 as in VFC (2). The result costs
X^o(1) for each fixed k,h,k',h'. The incomplete term obeys
 sqrt(Q0 (D,Q0)) << e0 sqrt(W) V
                      sqrt((D,w)(M,v)(M',v')).
Sum w first at fixed v,v' and then the other two independent
gcd means. The excluded units, extra divisors and partial
summation are precisely as in VFC; all j cuts after Cauchy
remain intersections of intervals and unit requirements.

After dividing by (I J)^2 the Cauchy square is thus bounded by
   X^o(1) [Z/V + Z^2/(W V^2) + Z^2 e0 sqrt(I V)/J].
The middle term follows from W J times J Z^2 before division.
It costs at most a constant times (Z/V)^2, so the first two
terms save a power by the selected lower threshold.
For the last term KEEP THE ACTUAL A,B in Z, since J=B/g:
  Z^2 e0 sqrt(I V)/J
     << X^(4s) A^(5/2) B sqrt(V)/(T^2 sqrt(g))
     << X^(4s) T^((5a+2b+zmax-eta-4)/2) <= X^(4s) T^(-eta/2).
Take s sufficiently small and restore all factors and sums
as in VFC. This proves the assertion with strict margins.

There is a real restriction of this method: the choice of v*
must have exponent strictly larger than m for the diagonal and
strictly smaller than 4-5a-2b for the incomplete term at g=1.
Their gap equals 5-6a-3b. Even ideal factor availability cannot
open it at a=b=4/7. This restriction is on the estimates, not
a lower bound on the original signed integral.
