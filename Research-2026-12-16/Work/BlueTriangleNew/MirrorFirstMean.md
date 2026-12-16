# A simultaneous d,t mean square in the first cell

Paper estimate for the whole continuous mirror off-diagonal q<q', small
and large alike. Use the notation of BlueMirrorAssembly, g=(q,q'), q=gu,
g~G,u~U,a~Y the first numerator. Take 1<=a<u. Suppose for fixed delta>0
    Y² >= U X^delta,     G Y >= U X^delta,
    X Y >= G U³ X^delta.                                      (1)
Then the total over all such doubled boxes, with NO restriction in the
second denominator above q, is O_delta(X^(1-eta)) for some eta>0.
First-side interval cuts as in MirrorPolySpacing are allowed. No RH used
in this estimate beyond the reduction to the mirror.
Example: exponents G=.20,U=.29,Y=.18 work at delta=.02; a second
denominator of exponent .96 (so P has exponent .25> .18) is included
in the complete sum, not estimated in isolation.

## Set-up

Write H=X/(G U²). We have G,H >= (U/Y) X^delta, U>=Y up to constants,
and GU<<X^(1-delta). Distinct fractions with q'<=q and this gcd are
separated by >=g/q²>>X^delta/X. Also u>1, excluding the diagonal.
Thus restore ALL second denominators for this gcd by MirrorCollapsed
sections 1-2. Use the arithmetic and notation of MirrorAllLater:
g=dr, t=ru, q=dt, n=dm, d~D,r~R,t~T, so DR comparable to G,
T comparable to RU. The letter D does not denote lcm. Fix the shift
y=X(alpha-a/q) and open the harmonic p,e parameters as there.
In all estimates X^o(1) absorbs fixed log powers and divisor factors.
For clarity the normalized summand before summation over d,t,a,r is
a weight O(X^o(1)/(YR)) times
  e(Xa/(dt)) sum_m V(dm)e(-ma/t)
     sum_{f|m,(f,dt)=1} mu(f) log_+(M/(dre f)),                  (2)
V(x)=chi(x)exp(-x/X)e(-xy/X), M=3X. Here e as a divisor is distinct
from e(.) the character. Outside the usual size and coprimality tests,
d arithmetic is exactly mu²(d) 1_{(d,tpa)=1}, as detailed there.
Weights after this extraction have the same variation bound in d
or a separately. Use
 log_+(M/(dre f))=int_0^log M 1_{dr<=exp s}1_{f<=M exp(-s)/e} ds.
This separates f from both d,r at once.

Expand (f,t)=1 by l|f,t and put m=l n, t=l t'. Write J=Y l/T.
The rational frequency is now a/t'. This reduction of the denominator,
together with summing r|t BEFORE Cauchy, is essential.
For distinct reduced classes the spacing is >>l²/T², and relative to
X/(Dl) the large sieve costs
    O(1+T² D/(X l)) = O(1+R/(H l)).                              (3)

## Long repeats: J>=X^epsilon, epsilon=delta/10

Fix d,l and retain (f,d)=1 inside the polynomial. Its coefficients on n
are bounded by X^o(1) and independent of t,r,a. There are O((T/l)²)
classes, since a/t' is reduced, and each t has X^o(1) divisors r.
As in MirrorAllLater, geometric summation on a mod t' with the condition
(a,dl)=1 costs X^o(1) F(dl), with
  F(z)=sum_{b|z} min(1+J/b,1/||X b/z||).
Here (z,t')=1 by squarefreeness. Apply Cauchy and (3); the result is
 << X^(1+o(1))/(d l) * sqrt(1+R/(Hl))/R * F(dl)/J.
The R factor is bounded. Since J<<dl<=X^(1-delta) up to constants,
the sum over d,l saves a power by MirrorCollapsed section 4: omit
b>X^(epsilon/4) at cost O(X^(-epsilon/4+o(1))) in F/J.
For smaller b the same saving holds except when ||X/(dl/b)||<
X^(-epsilon/2). For z'=dl/b>=c X^(.75 epsilon), in each dyadic Z'
there are << X^o(1)(1+Z' X^(-epsilon/2)) exceptional z', by division
of X+k, |k|<=2Z' X^(-epsilon/2). Sum with weights 1/z' and 1/b.
This proves the claim in this case.

## Short repeats: J<X^epsilon

Expand (f,d)=1 by h|d,f with (h,l)=1. Remove V(dm) by two-variable
Abel as in MirrorAllLater, leaving common intervals for d and m before
the remaining d-dependent scalar and cuts. The n polynomial coefficients
now have size X^o(1) supported on h|n, length O(X/(D l)), independent
of d,t,r,a. For each (t,a), sum first over r|t, estimating each d sum
by partial summation and the common interval maximum
 S(t,a)=max_I |sum_{d~D,d in I,h|d,(d,tpa)=1}
                  mu²(d) e(X a/(dt))|.
There are X^o(1) possible r, not R. In particular one may drop the
r conditions and the test (a,t)=1 after Cauchy in the S factor only.
Define
 E²=l/(YT D²) sum_{t~T,l|t} sum_{a~Y} S(t,a)².
Cauchy and the large sieve with (3) and O(1+J) repetitions give,
for each h,l, the upper bound
 X^(1+o(1))/(R l sqrt(h)) * sqrt((1+T/(Y l))(1+R/(Hl))) * E.    (4)
Indeed the two norms before 1/(YR) are D sqrt(YT/l) E and
 X^(1+o(1))/(Dl sqrt h) sqrt((1+J)(1+R/(Hl))).
No maximum on d is taken inside the n sum without Abel separation.

## The mean square

We claim
 E² << X^o(1) { 1/(Dh) + TD/(X h²) + l/(Yh) }.                  (5)
First expand (a,d)=1 by b|a,d and use Cauchy with tau(a) choices.
Remove interval maxima by a dyadic tree in d. Each pair d,d' appears
in at most O(log X) blocks across scales. For fixed b put w=lcm(b,h);
then d,d' are multiples of w, a=b k. All d weights are now independent
of k; sum k geometrically after squaring. The d=d' terms contribute
 << X^o(1) sum_b 1/(b D w) << X^o(1)/(D h).
For d!=d' put Z=bX(1/d-1/d'). For each t the bound for k is a constant
times min(Y/b,1/||Z/t||). If the nearest integer is zero, the cost is
at most O(T D²/(b X |d-d'|)). Sum this over the O(T/l) choices for t,
then use sum_{d!=d',w|d,d'} 1/|d-d'| << D log(2D)/w². After normalization
this gives << X^o(1) TD/(X Y h²), which is stronger than needed.
If the nearest integer n is nonzero, k0=round(Z)-nt is integral with
|k0|<=2T+1 and t divides the NONZERO integer round(Z)-k0. Each k0
therefore allows only X^o(1) choices for t. Also
  min(Y/b,1/||Z/t||) << min(Y/b,T/(1+|k0|))
up to an absolute factor, since Y<<T and for |k0|>=1 the distance
|Z-nt| is at least |k0|/2. Summing in k0 gives << T X^o(1) per pair.
Thus these terms after normalization cost
 << X^o(1) (l/Y) sum_{b<=2Y} 1/lcm(b,h)² << X^o(1) l/(Yh):
write b=c b', c=(b,h)|h and use lcm(b,h)=h b'. This proves (5).

## Summation

Since J<X^epsilon, 1+T/(Yl) << X^epsilon T/(Y l).
After factoring X^(1+o(1))/(l h) in (4), the remaining squared factor
is at most a constant times
 X^epsilon (1+R/(Hl)) ( U/(G Y l) + G U²/(X R Y l) + U/(R Y²) ).
For the first term the extra R/(Hl) costs at worst U/(H Y) since
R<<G. For the second use G U²/X=1/H. For the third use H>=1.
All terms in parentheses, including the extra products, are
O(X^(-delta)) by (1). Sum harmonically over h,l. This proves the
power saving in the complete first-cell range (1), with both large and
mixed denominators. The proof does not separate deep lcm subintervals.

