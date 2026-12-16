# Two simultaneous frequency bounds for the large-large reflected sum

Paper theorem under ordinary RH in the setup of SharpMirrorMovingDivisor
and BlueMirrorAssembly, for the actual physical middle masks and
dyadic denominator/numerator boxes. For fixed 0<delta<.01, sum the
large-large boxes with D>X satisfying
    G>=U X^delta,    U^3<=X^(1-delta),   GU^2<=X^(1-delta) sqrt(Y),
    GU^3>=X.                                                      (1)
They cost O_delta(X^(1-eta)) for some eta>0, with no lower bound
on Y/P or on P beyond D>X. For example the exponents of G,U,V,Y
may be .36,.27,.40,.01: P has exponent .03, GU^3 has exponent
1.17, and V is well BELOW U^2. This is a different result from
a mere enlargement of the large-V condition. The GU^3<X region
with V>=X^delta already follows from SharpMirrorMovingDivisor.

Use the notation of that file. Consequences of (1) are
   q^2/X >> X^delta,  T=XY/(GU)>=U sqrt(Y) X^delta,
   U sqrt(Y)>=X^delta,  G>=X^delta,   P<<U.                       (2)
The first follows from (GU)^2=(G/U)(GU^3); the third from
GU^3>=X and the third condition of (1). For P<=4 apply the direct
section 4 of that file. Only G and T have to be at least fixed
powers there. Below take P>4, so u>1. Fix kappa=delta/10.

## 1. Large s f before restoration

Open both s and f in the second primitive inclusion-exclusion.
For s~S,f~F such that S F>=P X^kappa keep both narrow kernels.
Write v=f b, a'=s f r, k=f j. Then
         0<|j|<<P L^3/F,           a b-j=s u r>0.
For fixed a,b,j there are only X^o(1) choices of the PAIR s,u,
since both divide the same nonzero integer. The count needs no
comparison between b and su. There are O(G/S) possible c=g/s,
O(F) possible f and O(V/F) possible b. With the absolute amplitude
X^(1+o(1))/(G V a) as in SharpMirrorMovingDivisor section 4, the
combined cost is at most
           X^(1+o(1)) P/(S F).
There is no hidden factor U. All logarithm indices have already
been paid for in the subpower.

## 2. Small s f: the second phase

For all remaining blocks S F<P X^kappa restore the second kernel
as in MirrorBeyondTaper, fixing s,f separately. Use g=sc, v=f d w,
u=d h z, ell=h y, (ay,z)=1, and
   C=G/s,  Z=U/(dh),   B=V/(Fd),  Delta=Y F d/P,   J=X/(GV).
The two phases are e(Xa/(s c u)), e(-a y w/(s z)).
We have B Delta=T. Expand (c,dw)=1 with e|c,w since (c,d)=1.
Use the moving divisor procedure of SharpMirrorMovingDivisor
section 3 for EVERY e~E including E=1. Thus
    c=e c',  w=e m w'',  m~M with all primes dividing e.
Here m=1 is allowed. At fixed e only X^o(1) such m are possible.
The w'' polynomial has fixed Mobius coefficients coprime to
d s f m_2 and the other fixed tests of that section. No dependence
of its arithmetic on c',a,z,y,e,m remains. The sample frequency
is a y e m/(s z), the length B'=B/(EM), and Delta'=EM Delta.

Use interval maxima in c' and w'' after double Abel summation.
The bound for the sum of squared w'' maxima over a,z,y,e,m is
   << X^o(1) Delta (B+s Z^2) B,                                   (3)
exactly as in the last display of SharpMirrorMovingDivisor section 3.
The count of these sample indices is at most
   X^o(1) E Y Z s F J/h.                                         (4)
In particular the positive integer y has length at most O(s F J/h).
All additional cuts on a,e,z,y,m can be kept in (3),(4). The
mixed variations on the c',w'' rectangle cost at most log powers
uniformly in the samples: rescaling by e and em leaves the
logarithmic derivative estimates unchanged.

## 3. Small s f: the first phase in mean square

Put R=C/E. The maximal c' sum has length O(R) and phase
            e( T [ (a/Y) (E Z/(e z)) ] [ R/c' ] ).
Here the brackets are merely parentheses. In a nonzero term
(a,e z)=1. The first bracket lies on a bounded interval with
spacing >>1/(Y E Z) between distinct values, and only X^o(1)
repetitions from factoring e z. Keep y,m out of this count:
they cost just X^o(1) s F J/h since m is sparse for each e.

The c' arithmetic consists of mu(c')^2 and tests of coprimality
to a fixed polynomial-sized integer and to sample-dependent
integers (including a,u,e). Expand the latter by divisors l|c'
of their product. Each sample uses X^o(1) such divisors, hence
Cauchy over l and extension to all samples for each l is allowed.
The resulting sequence is independent of the sample, has squared
mass O(R/l), and the second bracket has spacing >>l/R.
For any interval maximum one may first use a dyadic interval
decomposition on c' with O(log X) levels. At each level sum
over disjoint intervals, keeping the spacing l/R and the same
TOTAL squared mass O(R/l).

For clarity, for first coordinates xi in a bounded interval with
spacing >>1/H, second coordinates t_n with spacing >>1/K also
bounded, the additive integral sieve gives
   sum_xi |sum_n b_n e(T xi t_n)|^2
          << (1+H/T) (T+K) log(2+K) sum_n |b_n|^2 .
Indeed integrate over a bounded enlargement in xi, expanding the
square. Row sums are O(1+(K/T)log(2+K)); the normalized derivative
has the same estimate. Sampling by disjoint intervals of radius
a small constant times min(1/H,1/T) proves the claim by Sobolev.

Taking H=Y E Z, K=R/l and summing l<=O(R), the mean square
over the sample set of (4), normalized by that upper count
and by R^2, is bounded by
        X^o(1) (1+T/(YEZ)) (1/R+1/T).                            (5)
The trivial normalized bound 1 is also available. Nothing here
requires a cancellation estimate with arbitrary Mellin twists.

## 4. Accounting

Combine the square roots of (3) and (5) times the square root of
(4) and R by Cauchy. The factor relative to the original trivial
c bound C with the original sample count (no e,m) is at most
   X^o(1) E^(-1/2) min(1, sqrt((1+T/(YEZ))(1/R+1/T)))
     <= X^o(1) min(1, sqrt(1/C + 1/T + T/(CYZ) + 1/(YZ))).
Thus in (4) of SharpMirrorMovingDivisor, after summing the F choices
of f and charging C copies of X/G, one gets
   X^o(1) [1/(sqrt(s)d h) + U sqrt(F/V)/(d^(3/2)h^2)]
         min(1,sqrt(1/C + 1/T + T/(CYZ) + 1/(YZ))).               (6)
To square the bracket's second coefficient without the d,h weights
multiply each of the four terms by U^2 F/V. They are bounded by
  U^3 X^kappa/X,   G^2 U^4 X^kappa/(X^2 Y),
  (U/G) X^kappa d h,   (G U^2/(XY)) X^kappa d h
respectively, up to constants, since s F<<P X^kappa. All save
at least X^(delta-kappa) apart from d h. The square root of d h
is absorbed by the d^(-3/2) h^(-2), allowing a logarithmic sum.
For the first coefficient there is no need to sum a loss in d h.
In fact the multiplier from the c' sum and sample count is ALSO
at most X^(-lambda+o(1)) for some fixed lambda>0 whenever
s<X^(delta/4). If E>X^(delta/4) simply use E^(-1/2); otherwise
R>>X^(delta/2) and T>=X^delta. The squarefree reciprocal estimate
of SharpMirrorSmallNumerator (6') gives the required uniform bound
for each c' interval, with all original coprimalities including e.
Combine this bound and (5) by taking the smaller c' norm BEFORE
multiplying by (3), so either coefficient can use whichever is
stronger. If s>=X^(delta/4), 1/sqrt(s) itself suffices. Now summing
1/(dh) costs only log powers. Finally sum C=G/s over s<=O(G),
the doubled boxes and the logarithm indices, at subpower cost
after restoring the common X/G. This proves (1).

## 5. Stronger result for small first frequency by exposing squares

In (1) one can REPLACE GU^2<=X^(1-delta) sqrt(Y) by
               G U^(5/3)<=X^(1-delta) Y^(2/3).                   (7)
The other three tests remain. For instance G,U,V,Y of exponents
.54,.25,.34,.01 qualify for delta=.005, with GU^2=X^1.04.
Indeed T>=X^delta U^(2/3) Y^(1/3) and U^2 Y>=X^(3delta/2),
so the direct bounded-product proof and the first-coefficient
argument remain valid. For the second coefficient improve (5)
to
      X^o(1) [1/T^2 + (1+T/(YEZ))/R].                             (8)
In particular there is NO remaining 1/(YEZ) term independent of R.

Here are details. Combine ALL c' coprimality conditions into a
single product, expanding by l as in section 3. Expand mu(c')^2
also, by square divisors n^2|c'. The resulting sequence is
constant on multiples of m=lcm(l,n^2). Split at m=c0 R/T, for
a sufficiently small fixed c0 (depending only on the fixed
factor widths). For smaller steps the first derivative test in
the integer c'/m gives O(R/(m T)) uniformly over all intervals:
the reciprocal phase derivative has constant sign, is monotone,
and has magnitude comparable to T m/R and less than 1/2.
For every fixed l,
   sum_{n<=O(sqrt R)} n/m
      = (1/l) sum_n gcd(l,n^2)/n << X^o(1)/l                      (9)
when l is squarefree, since gcd(l,n^2)=gcd(l,n) and one may
sum over divisors of l. The l here are squarefree because the
coprimality expansion has Mobius weights. Thus the small steps
give O(X^o(1) R/T) pointwise even by absolute summation over l,n.

For the remaining steps first use Cauchy over l at a sample
(costing X^o(1) since l divides its fixed product), then weighted
Cauchy over n with weights 1/n (costing O(log X)). Extend to
all samples for each l,n. The second bracket now has spacing
>>m/R>>1/T, so the same integral sieve and dyadic maxima
argument give
     << X^o(1) (1+T/(Y E Z)) R/m
for the average square at this l,n, with the same normalization
by the count (4), before division by R^2. Sum with weight n
using (9), then over l<=O(R), to obtain exactly (8).
All other estimates still act on the original w'' and c' sums
before these expansions, by Cauchy on that product as in section 4.

After accounting for E, the squared multiplier is now bounded by
     X^o(1) [1/T^2 + 1/C + T/(C Y Z)] .
Only the first term is new. Its product with U^2 F/V is
     << X^kappa G^3 U^5/(X^3 Y^2) <= X^(kappa-3delta)
by (7). The other two terms were treated above, proving the
extension. Here the actual c' interval maxima, not arbitrary
Mellin-twisted c' weights, are important.

