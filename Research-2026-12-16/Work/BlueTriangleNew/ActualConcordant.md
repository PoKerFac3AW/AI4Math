# The two complete concordant quadrants of the actual squared triangle

Paper result, ordinary RH. Use f=Lambda-1 on positive integers,
zero otherwise, L=log(2X), X a large integer, and
 S(n)=sum_{a,b>=1,a+b<=n} f(a) f(b).
Let E_n denote normalized counting over the integers in [X/2,X]
or over n=floor(XU/u) with integers U<u<=2U and real
 U>=exp(C L^(2/3)(log L)^(1/3)), C a sufficiently large constant.
In S(n)^2 write d=a-a', e=b-b', and let R_n(condition) denote
the signed sum of f(a) f(b) f(a') f(b') with that condition and
a,b,a',b'>=1, a+b<=n, a'+b'<=n.

Then for either center measure
        |E_n R_n(d e >= 0)| << X^2 L^2.                             (1)
In particular
        E_n S(n)^2 = 2 E_n R_n(d>0,e<0) + O(X^2 L^2).              (2)
This is an estimate of the signed mean, NOT of the mean of the
absolute value or at a prescribed center. It has no short-offset
restriction. The latter strict quadrant still includes its own
small offsets: an estimate for a strip with both signs included
does not automatically estimate an intersection with a quadrant.

## 1. Ordering and the exact diagonal

Set A(m)=sum_{1<=j<=m} f(j), H=A^2, B=f^2, with zero at
nonpositive indices. Delta H(m)=H(m)-H(m-1), and * denotes
additive convolution of sequences zero on nonpositive indices.
Write P for inclusive prefix summation. On d,e>=0 the smaller
triangle constraint is automatic. Summing 1<=a'<=a and
1<=b'<=b gives
 R_n(d>=0,e>=0) = P((f A)*(f A))(n).
Since 2 f A = Delta H + B, exactly
 4 R_n(d>=0,e>=0)
       = Delta(H*H)(n) + 2(H*B)(n) + P(B*B)(n).                   (3)
The other closed quadrant is equal by interchange. Their
intersection is d=e=0, with weight P(B*B). Hence
 R_n(de>=0) = Delta(H*H)(n)/2 + (H*B)(n) - P(B*B)(n)/2.           (4)
There is no axis omitted and the double equality occurs once.
Strict single-coordinate replacements a'<a replace +B by -B
in the corresponding factor. The two opposite open quadrants
are equal by interchange and complementary to (4), proving
the reduction in (2) subject only to (1).

Chebyshev gives sum_{m<=X} B(m)<< X L, paying P(B*B) even
pointwise. The uniform shifted Cramer estimate
 E_n A(n-m)^2 << X  (0<=m<=X)
from ActualSharpWindow (7) pays E_n (H*B)(n) << X^2 L.
Only the discrete derivative remains.

## 2. A sufficient fourth moment

We record the bound
             sum_{m<=X} A(m)^4 << X^3.                              (5)
Here is one proof to avoid paying the fourth power of a logarithm
at the ends. On a real doubled interval Z<=x<=2Z use the usual
truncated explicit formula for psi(x) under RH at an avoiding
height comparable to Z, giving
 psi(x)-x = - sum_{|gamma|<=T} x^(1/2+i gamma)/(1/2+i gamma)
                    + O(log^2(2Z)).
The near-integer error is at most O(log(2Z)), including jumps.


For clarity the displayed formula follows by Perron at
1+1/log Z, height T in [Z,Z+1] at distance >>1/log(2Z) from
zero ordinates. The at most three integers within 1 of x cost
O(log Z) by the bounded sine integral (or by the usual minimum
in truncated Perron). At distance k>=1 with n comparable to x
the error is O(log Z/k) per integer, and the noncomparable tail
costs O((x/T) sum_n Lambda(n)/n^(1+1/log Z))=O(log Z).
Shift to -1/2. The standard local partial fraction expansion
of zeta'/zeta and unit zero count give O(log^2 Z) on the
horizontal edges, so the integrals there are O(log^2 Z); the
new vertical costs O(Z^(-1/2) log^2 Z) by the functional equation.
The pole at zero of the Perron kernel contributes O(1).

With y=log(x/Z), the normalized zero sum on a band
V<=|gamma|<2V (V>=1) has sup O(log(2V)). Its squared integral
over 0<=y<=log 2 is O(log^2(2V)/V): majorize by a smooth
compact bump in y and sum the rapidly decreasing Gram kernel
using O(log(2V)) ordinates per unit interval, counted with
multiplicity, and coefficients O(1/V). Hence its fourth norm
is O(log(2V)/V^(1/4)), summable over doubled V. The bounded
low ordinates cost O(1). Restore sqrt x, apply Minkowski and
use psi(x)-floor x=A(floor x) to obtain (5) after summing
over doubled scales. In particular ||H*H||_infty << X^3 on
indices <=X by Cauchy. Thus the average of Delta(H*H) over
the integer interval is O(X^2) by telescoping. This reasoning
works for weights with supremum plus total variation O(1/X),
by partial summation.

## 3. Transferring the signed derivative to sparse weights

Cut H to 1<=m<=X, writing H0 for this sequence, and use hats
for Fourier series with e(-m alpha). For n<=X, Delta(H*H)(n)
is exactly the coefficient of
               (1-e(-alpha)) H0hat(alpha)^2.
Its absolute Fourier integral is O(X^2 L^9). Indeed
 |alpha| << sum_{h dyadic, 1<=h<=X} |1-e(-h alpha)|^2/h + 1/X
on the unit circle, by taking h comparable to 1/|alpha|
when possible. Parseval applies to the right. For 1<=h<=X
the internal sum of squared increments of H0 is
 << sup_{m<=X}|A(m)|^2 sum_{1<=m<=X}|A(m)-A(m-h)|^2
 << X^2 h L^6
by the RH pointwise estimate and BlueMirrorAssembly (2),
including the zero extension at the left. Across the right
cut there are at most h terms O(X^2 L^8) each. The diagonal
term X^(-1) sum H0^2 is acceptable by (5). Summing proves
the stated Fourier bound.

ActualRoundedTransfer (1) now transfers this single signed
coefficient with error
             << exp(-c (log U)^3/(L+log U)^2) X^2 L^9 << X^2.
Indeed apply it directly under the Fourier integral. The continuum
weights of floor(X/v), 1<=v<=2, are X/(m(m+1)) on complete
integer cells, with at most two partial cells at the ends.
Their supremum plus total variation is O(1/X). Thus section 2
pays the continuum mean, including floor(X/2) if X is odd.
This proves (1)-(2) on both center measures.

