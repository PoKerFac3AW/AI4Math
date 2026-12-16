# Keeping the whole translate through spectral completion

Paper proof, not Lean. Continue VaughanCRTTranslate, with the same
VaughanTrueFrame parameters and weights. For any fixed delta>0 the
conclusion for ALL entries with Y Z >= K^(1-eta) holds for
                     delta <= h <= 1/29-delta.                     (1)
Near the balanced transition R S=K^(1+o(1)), t=log_K(S/R)>=0, the
new condition is 24h+5t<1 with fixed margin, in place of 28h+5t<1.
Thus t=0 permits h<1/24. Here a,eta and all auxiliary losses are
taken small in terms of the margins as before. All results concern
the original signed entries, with one common s, no GRH or averaging
over the center. The smaller cofactor products remain unresolved.

The input is Pascadi, https://arxiv.org/pdf/2611.34917, Corollary 4.5
(pp. 35-36), with his X=1; see also his (3.33)-(3.35) and section 4.3.
We give the sparse, large-translate adaptation explicitly. In
particular his final estimate for an initial interval in the numerator
is not being applied to a translate of that interval.

## 1. The amplified square

Keep section 2 of VaughanCRTTranslate and its use of the unbalanced
branch t>h+beta unchanged. In this note reset local notation:
A=R, X=D E S as there, B=X/A>=1, N=floor(K/g). We need to save a
power over AX in
 T=sum_{m~X} beta_m sum_{p~A prime,(p,m)=1} alpha_p
                        sum_c v_c e(c inv(m)/p).
The c are signed k(N+u) as in section 3 there, of magnitude at most
AX K^epsilon up to constants, with at most Y=K^y terms, y=h+O(nu),
nu=4a+eta+2epsilon. All coefficients have modulus at most one.
Take Z=Y B K^tau for small fixed tau>0. Use
                 Y^2 Z B^(-1/2) < A^(1/4) K^(-sigma)              (2)
for some fixed sigma>0. In the limit nu,tau -> 0 this is exactly
3h+t/2 < (1-t)/8. This proves the margin in (1) when t<=h+beta
for sufficiently small beta. In this usage Z^2=o(A), Z/B grows by a
power, and the joint-index recovery by rounding in
VaughanCRTTranslate section 3 applies. One may allow a fixed small
epsilon power loss in all estimates below, absorbed by the margins.

Partition p into fixed intervals of length A/100, working separately
on each, with the eventual smooth majorants supported on intervals
of length at most A/50 inside [A/2,3A].
Amplify by primes Z<=l<=1.01Z dividing none of the c, using the correction
for (l,m)=1 of SharpArithmeticTranslate. Cauchy in m and the classes
lp modulo m bounds |T|^2/(AX)^2 by K^o(1)/(A^2 Z^2) times the sum
of squares over integer m and its classes. Majorize the m interval
by a fixed nonnegative smooth W(m/X), supported inside (1/2,3).
The equal amplifier bound of SharpArithmeticTranslate is unchanged:
 O(K^o(1) (1+B) Y/Z (1+Y/A+Y sqrt(A)/X)),
which saves a power. It follows by completion in m, using a smooth
weight by partial summation.

For different amplifiers use x=p1,y'=p2; henceforth write w=p2,
to avoid y as an exponent. Put
 d m = l1 x-l2 w,    0<|d|<=Z/(2B),    (d,l1 l2)=1.
Here |l1 x-l2 w| <= .06 Z A by the narrow ranges, so d is smaller
than every amplifier, including those of all other tuples.
Keep d in a single doubled size D (new notation). Partition ordered
pairs l1,l2 by the first binary digit at which their indices differ
and its orientation. For each such class the sets of possible l1
and l2 are disjoint (use just the digit at that position); the
earlier matching digits need not be discarded. There are O(log K)
classes. The phase, modulo 1, is
 d(l1 c1-l2 c2) inv(l1 x)/(l2 w) - d c1/(l2 x w).                 (3)
The last term is real with scaled derivatives O_j(K^epsilon),
since |c1|<<AX K^epsilon, D<<Z/B. For each tuple enforce
 (w,d l1)=1, (x,w l2)=1, l1 x=l2 w mod |d|.
These are exact on the original primes: (x,w)=1 follows since
x=w would imply m|l1-l2, impossible, and the remaining unit
conditions for m follow from d m=l1 x-l2 w.

Cauchy over x,w removes both prime weights. Extend BOTH to integers
using smooth positive majorants on scale A; only after doing this
expand the square. Thus the normalized unequal-amplifier cost per
class and D is at most
                 K^o(1)/(A Z^2) sqrt(sum_{tuples i,i'} |P(i,i')|),   (4)
where P sums over x,w with the two sets of constraints and phases
subtracted, multiplied by both W weights, the smooth majorants and
real corrections. Before pairing there are O(Z^2 D Y^2) tuples.

## 2. Cheap pairs

Write g_i=d(l1 c1-l2 c2)/(l1 l2). Equality g_i=g_i' gives
K^o(1) partners per tuple by the recovery proof in
VaughanCRTTranslate: reduced denominator l1 l2, then divisor
choices d, then rounding for k1,k2 and the step in u1,u2. Each
costs O(A^2/D) by the first congruence, giving K^o(1) Y/Z in (4).

For g_i different, first handle a repeated amplifier (l1=l1'
or l2=l2'). We claim the cost per pair is O(K^O(epsilon) A^(3/2) Z).
Indeed put b=lcm(|d|,|d'|), s0=lcm(l2,l2'), r0=lcm(l1,l1').
Inconsistent congruences give zero since (w,b)=1. Otherwise x=z w
mod b with z a unit; also (b,r0 s0)=1 since |d|,|d′|<Z. The inverse phase is
                 G inv(r0 x)/(s0 w),    G=r0 s0 (g_i-g_i').
Complete the x progression modulo s0 w. The total variation of the
two W weights in x is O(1) even in narrow windows. Weil for
composite Kloosterman sums gives O(K^O(epsilon) sqrt(s0 w)
sqrt((G,s0 w))) since b is a unit modulo s0 w and
A<=O(s0 w). Sum over w~A by the divisor bound
 sum_w sqrt((G,w)) << A K^o(1).
The remaining sqrt((G,s0)) is harmless: if l2!=l2' it is one
by the exclusion of prime divisors of c and |d|,|d′|<Z; if l2=l2' use s0<=2Z and sqrt(s0 (G,s0))<=2Z.
Thus the claimed cost holds. Only an O(1/Z) fraction of the crude
pair count have any repeated amplifier. Their average cost over
all pairs is consequently O(K^O(epsilon) A^(3/2)).

## 3. Two smooth variables; no derivative loss in the thin direction

Let the four primes be different, g_i!=g_i'. Now
 s0=l2 l2', r0=l1 l1', b=lcm(|d|,|d'|), d0=gcd(|d|,|d'|),
 G=r0 s0 (g_i-g_i') !=0, (G,r0 s0)=1.
The inverse phase and progression are as above. Set
        r=b r0, s=s0, q=r s, T0=Z/(D B) >> 1.
The constraints on the two variables are precisely
       (w,r)=1, (x,s w)=1, x=z w mod b.
Poisson on this progression gives the zero and nonzero modes
  1/(b s w) sum_n e(n z inv(s)/b)
    S(G inv(r), n; s w) integral F(x,w) e(-n x/(b s w)) dx.          (5)
Here F includes the real phases and W factors, the sign of n
corresponds to the negative Fourier transform, and the inverse
of s in the first phase is taken modulo b. To verify, represent
x mod b s w by its residues z w mod b and u mod s w. The additive
character at n splits as displayed and e(n inv(b) u/(s w)).
Replace u by b v in the complete sum. This proves (5).

The zero mode is O(A K^o(1)/(b s)) after summing w, using
(G,s)=1 and the Ramanujan bound with sum_w (G,w)<<A K^o(1).
For n!=0 put x=(l2/l1)w+(A/T0)v in the integral.
The first W confines v to a bounded range; the second has argument
 (l1' l2/l1-l2') w/(d' X) + l1' A v/(d' X T0).
It is identically irrelevant unless the coefficient of w/A is
bounded, and otherwise has bounded scaled derivatives. The linear
phase at the translation contributes e(-n l2/(l1 b s)), independent
of w. It combines with e(n z inv(s)/b) as e(n t/q) for an integer t,
because l1|r0. The remaining integral equals A/T0 times a smooth
function of w/A and n/(T0 b s), with rapid decay in the second
variable, costing arbitrary small fixed powers from the real phases.
More precisely derivatives of fixed order of F in the new variables
are O_j(K^(C_j epsilon)), and its real oscillatory parameters are
O(K^epsilon); one can instead discard tuples with |c|>C A X and
recover the entire tail by smooth dyadic partition and the original
Schwartz decay as detailed below.

Apply Pascadi Corollary 4.5 with his X=1 (so his W condition is
automatic), a single weight, level q=r s, C=A, M=|G|, N=J on
doubled modes |n|~J. Both signs are allowed, by reversing both
Kloosterman arguments if G<0. Put kappa=(G,q), theta=7/64.
Below we first suppose |c|<<AX, J<=T0 b s, the principal sizes.
Then J/q<<1 since T0<<Z, and
 M<=M0=C1 A X D Z^3,      M0 (T0 b s)/(r s^2 A^2)<<1
with a sufficiently large fixed constant C1. After the factor
A/(T0 b s), the corollary bounds the sum over w,n by
 K^o(1) A Z^2 T0^(-1/2) (J/(T0 b s))^(1/2)
 (1+(kappa M)^(1/4)/sqrt(q))
 (1+A^2/(r J) min(kappa,q^2/M))^theta.                              (6)
The right side increases with J since theta<1/2. For the term
involving M^(1/4) use q^2/M in the minimum; since theta<1/4,
we may replace M by M0 in that product, and
       A^2 q^2/(r T0 b s M0) << 1.
For the other term one can use kappa<=q, so its exceptional factor
at J=T0 b s is O(1+(A^2/(T0 b))^theta). Below we sharpen this using
the same gcd average as for the M term.

## 4. Sum over complementary divisors

Write d=d0 j, d'=d0 j', (j,j')=1. Put
 P=l1 c1-l2 c2, P'=l1' c1'-l2' c2', both nonzero. We have
   kappa <= d0 (j,P') (j',P),        b comparable to D^2/d0.
This follows by dividing G and b by d0 and reducing modulo j,j'.
For fixed primes and c's the sum of (j,P')^(1/4) over |j|<=2D/d0
is O(K^o(1) D/d0), by summing divisors; the same holds for j'.
Consequently the average (dividing by D^2, allowing zero terms
for inadmissible pairs) of kappa^(1/4)/sqrt(b) is
 O(K^o(1)/D) since sum_{d0>=1} d0^(-2+3/4) converges. Likewise
the average of kappa^theta is O(K^o(1)).
In (6) the term without M^(1/4), using kappa in the minimum,
has average
 << K^o(1) A Z^2 T0^(-1/2) (1+(A^2/Z^4)^theta)
 << K^o(1) A^(3/2),
since Z^2<<A. The other term has average
 << K^o(1) A T0^(-1/2) (A X D Z^3)^(1/4)/D
  = K^o(1) A^(3/2) B^(3/4) (Z/D)^(1/4).                            (7)
The J sums cost at most logarithms. If J exceeds T0 b s, the
bound for (6) with all original corollary factors grows at most
polynomially in this ratio; rapid decay absorbs the excess.

For clarity on smooth constants: when |c|<=AX K^epsilon one may
separate the real factor exp(-2 pi i d c1/(l2 x w)) on x/A,w/A
by a Fourier series with polynomial total cost in 1+max|c|/(AX).
Alternatively use the near-diagonal structure of the actual source:
partition k dyadically by 1+|k|N/(AX) comparable to R0>=1. The
input Fourier coefficients from the original Fhat in
VaughanCRTTranslate section 2 obey O_B(R0^(-B)) for every B, even
after any fixed number of scaled differentiations and the real CRT
phase. They may be extracted before amplification, one k-size at a
time. In (5) divide F by R0^j for a sufficiently large FIXED j to
apply the corollary, losing only a polynomial in R0, absorbed before
summing the original separated estimates. To justify the finite
seminorm assertion directly: for any fixed saving margin use the
corollary with a fixed small epsilon' and single weights. Its
normalized linear functionals on smooth functions on one fixed
compact support are uniformly bounded on every bounded set by the
stated uniformity (or, for a sequence of tests tending to zero,
by the same assertion). Hence some fixed number of seminorms
controls them: otherwise for each j choose a test with first j
seminorms <=1 and normalized output >j; these tests are bounded
in every seminorm, a contradiction. Fixed seminorms of the Poisson
integral after the change to v cost a fixed power of R0 times any
prescribed fixed decay in J/(T0 b s), by integration by parts.
The remaining explicit corollary factors with M<=R0 M0 cost only
a fixed power of R0 as well. Thus (7) applies with harmless losses.

Combining (4),(7), the unequal noncoincident contribution is at most
 K^o(1) A^(-1/4) D Y^2 B^(3/8) (Z/D)^(1/8)
 << K^o(1) A^(-1/4) Z Y^2 B^(-1/2)
by D<<Z/B. This is the claimed saving by (2). The additional
K^O(epsilon) losses, the small outer CRT moduli, residue classes,
and small determinant tail all fit fixed margins by the order of
choices in VaughanCRTTranslate. This proves (1). No estimate for
a larger arbitrary all-ones matrix is inferred.
