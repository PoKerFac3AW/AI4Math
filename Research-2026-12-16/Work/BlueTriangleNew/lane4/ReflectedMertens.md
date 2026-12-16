# A genuine Mertens-window bound for the EE reflection

Paper estimate under ordinary RH, not Lean. Use DeltaFirstMixed.md,
section 4, with B=bu, C=cv and fixed b,c. The estimates below do not
assume a pointwise shifted Mobius conjecture. Their loss is explicitly
larger than the target logarithm.

Write L=log(3N), R0=(L/log(2L))^(2/3), E0=exp(C R0), with absolute
C allowed to increase. For a fixed M, h and common endpoint Y as there,
divide the EE sum by h. The contribution at fixed b,c, including all
a and the expansion of (u,v)=1 by any fixed subset of common divisors
k with weights mu(k), is at most
                         N E0/sqrt(bc).                              (1)
Here the expansion is made AFTER factoring the Euler density on
coprime u,v as detailed below; a subset means the same fixed subset
at all summation points. Extra interval cuts on u,v are allowed.
Summing b<=B0,c<=C0 thus costs O(N E0 sqrt(B0 C0)); in particular
polylogarithmically many small coefficients and all dyadic h cost
N exp(O(R0)). The estimate is not O(N log^2 N).

## 1. A fixed-length second moment

Let M0(x)=sum_{n<=x} mu(n), extended by zero for x<1. We show for
1<=H<=X<=4N (real H and X), with a harmless absolute enlargement
of the upper limit in X if needed,
 integral_0^X |M0(x+H)-M0(x)|^2 dx << X H E0.                          (2)

Inputs are the RH estimates of Bui, Florea and Heycock,
https://arxiv.org/pdf/2610.27591 , Theorems 1.3 and 1.4, k=1:
 |M0(x)| << sqrt(x) exp(C sqrt(log(3x)/log log(9x))) for x>=1,
 integral_T^(2T) |1/zeta(1/2+alpha+it)|^2 dt << T/alpha
for alpha=o(1), alpha>=C/(sqrt(log T) log log T).
Use T0=exp(R0), alpha=C1/(sqrt(R0) log R0), with C1 sufficiently
large, sigma=1/2+alpha. Take N sufficiently large throughout.
Then N^(2alpha)<=E0. In using the moment estimate at all T>=T0/2,
the small shift condition is along N tending to infinity; equivalently
one can take any sequence N tending to infinity and T>=T0/2.

Mellin Plancherel on Re s=sigma represents M0(x) by inverse transform
of P(s)=1/(s zeta(s)); the Mellin integral converges absolutely by
the first input and agrees by analytic continuation from Re s>1.
Split by
 chi(s)=pi^(-1/2) integral_{-T0}^{T0} exp((s-it)^2)dt.
The low part chi P is exactly the convolution
 integral_R M0(x exp(-y)) exp(-y^2/4) sin(T0 y)/(pi y) dy.
Indeed the bilateral Laplace transform of the displayed kernel is
chi, by Gaussian integration. On 1<=x<=10N the low part is bounded
by sqrt(x) E0: use the first input, bounding its exponential for
x exp(-y)>=1 by exp(O(sqrt(L)+sqrt(|y|))), and the Gaussian kernel.
Its derivative with respect to log x has the same bound: differentiate
the kernel in the convolution variable, costing at most a constant
times (T0+T0^2)(1+|y|) exp(-y^2/4), absorbed by E0. Hence for x>=H
the low increment is O(H E0/sqrt(x)), and x<=H is handled directly
for M0 by the first input. This gives (2) for the low contribution.

On sigma, the high part P1=(1-chi)P satisfies
 integral_{T<=|t|<2T} |P1(sigma+it)|^2 dt << E0/T   (T>=1),
and the integral for |t|<1 is O(E0). Indeed |chi| is bounded and
the second input applies for T>=T0/4. Below |t|<=T0/2, 1-chi is
O(exp(-T0^2/8)) by the Gaussian tail. The reciprocal there has
modulus at most exp(O((1+log T0)/alpha)): apply Borel-Caratheodory
to log zeta about 2+it for |t|>=3 with outer radius 3/2-alpha/2
and inner radius 3/2-alpha, using the polynomial bound for zeta.
On the bounded-height region one may instead apply the same argument
to log((s-1) zeta(s)), analytic on those disks, since the pole is
removed. This justifies the tail estimate even near low zeros.

On x in [D,2D], D>=H, the part of the inverse high transform with
|t| in [T,2T) therefore has squared L2 norm on [D,3D] at most
 O(D^(2sigma+1) E0/T)
by Plancherel. Its ordinary derivative has squared norm at most
 O(D^(2sigma-1) E0 T)
by the same argument multiplying by s/x. Consequently the increment
has L2 norm at most
 O(D^(sigma+1/2) sqrt(E0/T) min(1,H T/D)).
Sum the geometric series over dyadic T and include |t|<1 at T=1.
This gives squared norm O(D^(2sigma) H E0), which sums over D to
(2). All band expansions hold in local L2; the converging norm
majorant justifies the summation. No mean over N is taken.

## 2. Arithmetic factors, hard clipping and dilations

Let f(n)=mu(n) 1_{(n,R)=1} prod_{p|n}(p/(p+1))^j, j in {0,1,2}.
Then f=mu*g with g multiplicative and g(p^l)=1 for p|R, otherwise
1-(p/(p+1))^j, l>=1. Thus
 sum |g(n)|/sqrt(n) << exp(C sqrt(log(3R))) =: A(R).
Indeed the factors at p not dividing R converge absolutely; at the
others use sum_{p|R} 1/sqrt(p) <= sum_{m<=1+log_2 R} 1/sqrt(m).
By Minkowski (2) and the pointwise bound pass to f with losses
A(R)^2 and A(R), respectively. To see this for increment length H
and argument X, each dilation by n<=H costs squared norm
O(X H E0/n) by change of variable. If n>H, the interval contains
at most one multiple of n apart from measure zero and the cost is
at most H floor((X+H)/n)<=2XH/n. This covers all dilation sizes.
Integer endpoint versions follow by integration over unit cells
for integer H and X, enlarging X by one if needed.

Hard restriction of the coefficients to an interval of [1,X] changes
the moving sum only at windows crossing either endpoint (or suppresses
the sum outside). O(H) crossing integer windows each have squared size
O(X E0 A(R)^2) by the pointwise Mertens bound. The same bounds hold
after multiplication by a bounded function of bounded total variation
on this interval, with multiplicative constant controlled by the sup
norm plus total variation, by partial summation and Minkowski.

For a positive integer l<=N put
 U(i)=sum_{0<=d<2h} eta(d) 1_{l|i-d} f((i-d)/l)
with the above clipping and BV weights, zero-extended. Then
 sum_{i=1}^N |U(i)|^2 << (N h/l) E0 A(R)^2.                           (3)
For h<l each half-window contains at most one term, so this follows
by counting the h shifts. For h>=l group i modulo l: each half-window
has length floor(h/l) or ceil(h/l) in reduced integer indices, constant
in that residue, with sample range at most ceil(N/l). Apply the integer
bounds above on each residue, counting also the initial O(ceil(h/l))
windows crossing zero by the pointwise bound. This proves (3).

## 3. Return to the original EE signs

For fixed a with (a,uv)=1, expand E E = LL-LD-DL+DD. An L factor
on the u side has coefficient mu(s)^2/s, interval N/2<aus<=theta N,
bounded monotone weight log(N/(aus)), and demands (s,auv)=1.
The v-side variable is t. For a D factor set the corresponding s or
t equal to 1 and omit that interval and log weight. On coprime u,v,
each D contributes the bounded constant I rho(a) times the product
of p/(p+1) over u and over v separately. With j equal to the number
of D factors, now extend these separated weights off the coprime locus
and impose coprimality by sum_{k|u,k|v} mu(k). This order matters.
Writing u=k n,v=k m, the nonzero terms have k squarefree, (k,ast)=1,
and produce a bounded factor at k and two independent copies of f
with R=kast. Conditions such as (s,a)=1 are retained in the outer
sum, and their deletion in upper bounds is harmless.

Thus at fixed a,s,t,k the true reflected sum is exactly a sum of
products of the form U(i) V(M-i) on Y<i<M-Y, with dilations bk,ck.
Any dilation exceeding N has no terms. Cauchy and (3) bound its
absolute value after division by h by
 O( N E0 A(kast)^2 / (k sqrt(bc)) ).
Sum with the absolute outer weights 1/(a^2 s t). Since s,t,k<=N
and sum_a exp(C sqrt(log(3a)))/a^2 converges, the extra harmonic
sums and exp(O(sqrt L)) are absorbed in E0. This proves (1).

The loss visible here is a real one for this argument. The factor
N^(2alpha) from the Mellin line and the low-frequency cost exp(O(R0))
are not logarithmic. For a fixed finite set of parameters, a sufficient
stronger input would be the clipped (3) with E0 replaced by O(log N).
For summation over growing sets the arithmetic weights and the
harmonic k sum must additionally be budgeted; the fixed-parameter
criterion alone makes no such claim.

