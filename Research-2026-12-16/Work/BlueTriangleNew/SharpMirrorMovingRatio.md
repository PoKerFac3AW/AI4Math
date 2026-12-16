# Equal-real-part ratio bound at moving shifts

Paper lemma under ordinary RH. Natural logs; L=ceil(log(2X)),
l=log L. Fix a sufficiently small absolute b>0, and set
     a=1-b,   d=1+b/4,   |v|<=L^(1+b/2),
     h=(1+|v|)^a/L,    eta=v/L,    sigma=1/2+h.
In particular 1/L<=h=o(1). For every fixed B>=1 and
1<=Z<=X^B one has
   int_{-Z}^Z |zeta(sigma+it)/zeta(sigma+i(t+eta))|^2 dt
       <<_B Z exp(O_B(l^24+(1+|v|)^(1/3))).                        (1)
We need the small power of v, not a power of X. No inverse-zeta
moment at a shift 1/L is being taken independently of the numerator.
For fixed microscopic shifts compare B. Rodgers, Tail bounds for
counts of zeros and eigenvalues, and an application to ratios,
https://arxiv.org/pdf/1502.05658 Theorem 1.4. The moving shift and
variable real part in (1) are accounted for below.

## 1. Zero-count exponential moments

Write N(t) for the signed zero counting function on the full
real axis (positive ordinates counted at positive heights, reflected
oddly at negative heights). Put S0(t)=N(t)-M(t) with M a smooth
odd real function agreeing for |t|>=2 with
  t/(2 pi) log(|t|/(2 pi e)) + sign(t) 7/8 .
The endpoint convention at jumps is immaterial. We use:
* S0(t)<<log(3+|t|), and under RH S0(t)<<log |t|/log log |t|
  at large heights by Littlewood;
* K. Soundararajan, Partial sums of the Mobius function,
  https://arxiv.org/pdf/0705.0723 Theorem 2, under RH.

Fix L^30<=H<=2X^B and |y|<=L^5. For t uniform on [H,2H] write
D_y(t)=S0(t+y)-S0(t). For V>=l^20,
                Pr(|D_y|>V) << exp(-c V log V)                      (2)
with an absolute c>0, for sufficiently large X depending on B.
Indeed center the interval at t+y/2, half-length |y|/2, and cover
the possible centers by a constant number of doubled height ranges
comparable to H. The difference between the genuine main increment
and |y|/(2 pi) times the log of the center divided by 2 pi
(i.e. |y|/(2 pi) log((t+y/2)/(2 pi))) is O(1) by Taylor;
the allowed half-length is less than the square root of the
starting height. Set W=log H/log log H. Littlewood allows only
V<=C W for an absolute C. Apply that theorem at threshold
V'=c1 V with sufficiently small absolute c1 so the threshold is
in its allowed upper range. It exceeds (log log(2H))^2 since
log log(2H)<=l+O_B(1). Its exponent is
 -V' log(V'/log log H)+3 V' log log V'
up to harmless changes of the comparable height. This is at most
-c V log V: indeed log log log H<=log(2l) for large X and
log V>=20 log l. The bound counts points at mutual distances
at least 1; a maximal separated subset covers the exceptional
set by intervals of length 2, yielding (2).

It follows, uniformly in R>=0, that
 E exp(R |D_y|) << exp(O((1+R) l^20 + (1+R) exp(C2 R))) .         (3)
To see this split the tail integral at
max(l^20,exp(2(R+1)/c)), then use (2) above that point.
The constants C2 and the implicit constants in the exponent
may be taken absolute for all sufficiently large X.

## 2. A bounded-variation formula for the logarithm of the ratio

Put
 J(y)=1/2 log((h^2+y^2)/(h^2+(y-eta)^2)).
For |y|>=2(1+|eta|), |J'(y)|<<|eta|/y^2. Its total variation
satisfies
       A=int_R |J'(y)| dy << 1+log(1+|eta|/h)
                            << 1+b log(1+|v|).                     (4)
Indeed J tends to zero at both ends, has at most two turning
points when eta!=0 by solving J'(y)=0, and its absolute value
is bounded by log(1+|eta|/h) by the triangle inequality.
For eta=0 there is nothing to prove.

For H<=t<=2H as above,
 log |zeta(sigma+it)/zeta(sigma+i(t+eta))|
    = - int_{|y|<=L^5} J'(y) (S0(t+y)-S0(t)) dy + O_B(1).         (5)
Here are details ensuring that (5) has no cost proportional
to |eta| log H. Use the logarithmic derivative of the completed
xi function, under RH. Its Hadamard product grouped in opposite
ordinates gives the imaginary-height derivative of log modulus
    sum_gamma (x-gamma)/(h^2+(x-gamma)^2)
at height x, with symmetric convergence; equivalently apply the
canonical genus-one product at 1/2 after translation, whose
linear term vanishes by the even functional equation. Replace
dN by dM+dS0 in this formula and integrate from t+eta to t.
The dS0 term is the symmetric integral of J(gamma-t) dS0(gamma).
Its boundary terms vanish by S0=O(log(3+|gamma|)). Integrating
by parts and using int J'=0 allows subtraction of S0(t);
the tail beyond L^5 costs O_B(1) by (4)'s tail estimate and
|eta|<=L^(b/2).

For clarity the smooth dM term at any x between the heights
equals -pi/4+O((1+log x)/x) uniformly in 0<h<=1. To check this
replace M'(r) by (1/(2 pi)) log(|r|/(2 pi)), with O(1/x)
error from an integrable difference near the origin. Translate
by x and fold the two half-lines. The result is
   -(1/(2 pi)) int_0^infty y/(h^2+y^2) log((x+y)/|x-y|) dy .
Replacing the kernel by 1/y costs O(1/x): for y<=x/2 use
the bound O(y/x) on the log, and for y>x/2 rescale by x and
use integrability of the log singularity. The new integral
without -1/(2 pi) equals pi^2/2 by splitting at y=x, inversion
and the power series for log((1+u)/(1-u)). Thus the value is
-pi/4. But the gamma and elementary prefactors in xi have
imaginary-height logarithmic derivative -pi/4+O(1/x) by
Stirling. Hence the smooth main term
in the height derivative of log |zeta| is O((1+log x)/x). This
proves (5), with cancellation before integration in height.

## 3. Conclusion

Jensen against |J'|/A (put zero on the excluded tail) and (3)
with R=2A show that the mean of the squared ratio on [H,2H]
is at most the right side of (1) divided by Z. Choose b so
small that C2 times twice the absolute coefficient of b log(1+|v|)
in (4) is <1/6. The exponential term in (3) is then absorbed
by O((1+|v|)^(1/3)+l^24). On |t|<=2L^30 use directly
 |log |zeta(sigma+it)|| << (1+log(2+|t|)) log L
by the standard horizontal logarithmic derivative estimate
of MirrorFordCutoff (5), also at t+eta. This costs O(l^2)
in the logarithm. Reflect negative heights and sum the
doubled intervals, proving (1).

