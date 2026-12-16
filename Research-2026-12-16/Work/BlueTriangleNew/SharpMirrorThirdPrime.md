# A genuine outer-prime slice of the quartic signal

Ordinary RH. Paper estimate. Use BlueHarperQuarticSignal (BQS),
including its I+, X^.86<=T<=X, L=log(2X), h=K L^(-1/4),
c=2/7-4h and original taper a(n)=chi(n)exp(-n/X).
Write W=h log T. In the physical reduction BQS (6) we may
discard, in squared shell norm O(X L), the following whole
part of the signal AFTER one permitted smoothing of the field:
  n=p p' d r,   d prime >T^.38,   r<=T^(C h),   Omega(r)<=k,       (1)
for ANY fixed C>0, integer k>=0. This includes r=1 and
arbitrary small prime factors with multiplicity up to k.
One can put any additional bounded weight of r alone.
The smoothing and the meaning of the remainder are specified
below; we do not claim a hard physical subprojection of an
arbitrary small-norm error has small norm.

## 1. Smooth first, then split

Replace the interval indicator 1_{log(x p p') in log I+}
by its convolution in the log variable with a fixed smooth
probability bump supported on [-1,1]. Do this on the full
BQS P22 BEFORE restricting n. Keep p<p' in
 Jp=(T^c,T^(2/7+6h)] and x>1 squarefree; the original upper
bound on x is now redundant since x<=exp(1) T^(9h).
Any choices of open ends and even a singleton are allowed.
Only the unit logarithmic neighborhoods of the two endpoints
change. At each fixed p,p' the reciprocal-phi mass of x there
is O(1) by expanding x/phi(x) on squarefree divisors. Each p
has reciprocal mass O(h) over Jp by Chebyshev. The representation
is unique because x<T^.1 eventually. Thus the VHW H0 norm cost
is O(h^2), and the squared shell error O(X L). Here VHW denotes
VaughanHarperWindows. BQS section 2 on the resulting field
still applies verbatim by boundedness and the same size ranges
(the new support lies in the fixed-factor enlargement). We
can therefore use its physical leading coefficient with this
smooth log cutoff and sum over all x>1, writing the remaining
n/(p p') as m. For m satisfying (1), the displayed d is unique,
and c_x(n)=c_x(r) because p,p',d all exceed x.

The assertion is for this precise reduction: in the smoothed
physical expression keep only m NOT of form (1), at squared
error O(X L) relative to the initial sharp P22. The same
weight is used on the retained part; no resharpening on that
part alone is needed.

## 2. A uniform normalized large-prime moment

All moment norms below are in dt/T1 on either sign of a doubled
height band |t|~T1, T/L^4<=T1<=100T. Put s=1/2+it.
Write u0=log X-(4/7)log T. One may insert
 psi((log d-u0)/W) in (1), with psi fixed smooth compact and
equal to one on [-C-20,C+20]. Indeed log n=log X+O(log L)
on the physical support and both p,p' are in Jp. Throughout
the support of psi, d>T^.38 for large X. Then
            || sum_{d prime} psi((log d-u0)/W)d^-s ||_12 << 1.   (2)

To verify this, first replace the prime polynomial by all
integers weighted by Lambda(d)/log d. The higher prime powers
have bounded absolute sum after division by sqrt(d): the
squares by the bounded ratio of upper and lower LOGARITHMIC
endpoints and Mertens, the rest by absolute convergence.
Apply the explicit formula to the compact smooth log test
psi((u-u0)/W)/u, twisted by exp(-it u). Its order-j untwisted
derivative is O_j(1/(L W^j)). The pole contribution is negligible
by fixed-order integration by parts, since T1>=T/L^4, and
the trivial zeros contribute negligibly by the positive lower
endpoint. On RH the remaining absolute bound is
         O_A((W/L) sum_gamma (1+W|t-gamma|)^(-A)).
This is the usual Mellin contour shift of -zeta'/zeta with a
compactly supported smooth test, or the same explicit formula
as MirrorLocalRatio section 1 with both conjugate frequency
signs separated. There is no endpoint term for a smooth test.
On every translated interval of length 1/W at distance <=1
from t the zero count has L^12 norm O(L/W) by MirrorLocalRatio
(1), k=6, plus the smooth main term; translating the height
band changes at most a fixed number of neighboring bands.
Indeed sqrt(log(2+L/W))=O(L/W). Partition into those intervals
and use the summable decay by Minkowski; beyond distance one
the deterministic O(log(2+|t|+distance)) bound per unit
interval suffices. This proves (2) with the actual modulation
at u0, without a claim of cancellation between nearby zeros.

## 3. The short Ramanujan multiplier

Let z=1/W+i v. The exact Mellin multiplier in x, with x=1
temporarily included and c_x denoting the Ramanujan sum, is
 E_r(z)=sum_{x squarefree} c_x(r) mu(x)/(phi(x) x^z)
       =product_{p not dividing r}(1+p^-z/(p-1))
            product_{p dividing r}(1-p^-z).
The Euler product converges absolutely for fixed r on this
line. For Omega(r)<=k we have
 |E_r(z)| <<_k |zeta(1+z)| product_{p|r} min(1,|z| log p).      (3)
Indeed remove the zeta factor locally, leaving 1+O(p^-2)
at unmarked primes and (1-p^-z)(1-p^(-1-z)) at marked primes.
This also treats p=2 without dividing by a near-zero factor.

With arbitrary |b_r|<=1 supported as in (1), the normalized
twelfth moment of sum_r b_r E_r(z) r^-s is bounded by
     C_k |zeta(1+z)| (1+log(2+W|v|))^O_k(1).                    (4)
Apply the elementary Dirichlet mean-value theorem to the
sixth power; its length is <=T^(6 C h)<<T1. Every integer
formed by six such r has at most 6^(6 k) ordered factorizations
into six parts (assign labelled primes). Thus Cauchy and (3)
reduce the square norm of the underlying coefficients to
the bound
 sum_{p<=T^(C h)} min(1,|z| log p)^2/p
               <<_C 1+log(2+W|v|),
by splitting at log p=1/|z| and Chebyshev or Mertens.
Higher powers cost a bounded additional reciprocal mass,
and only k factors occur. The x=1 subtraction alone has
norm O_k((1+log L)^O_k(1)) by the same argument.

## 4. Mellin assembly with both large carriers

The normalized sixth moment norm of
     P_z(s)=sum_{p in Jp} p^(-s-z)
is O(sqrt(h)), uniformly in v: cube the polynomial and apply
mean value since 3(2/7+6h)<.95 eventually, using unique
factorization and sum_{p in Jp}1/p<<h. Hence the ordered
two-prime polynomial sum_{p<p' in Jp}(p p')^(-s-z)
has third moment norm O(h) by squaring and subtracting the
diagonal, the latter bounded trivially by the same prime sum.

Let F be the smoothed indicator of log I+. Mellin inversion
uses F*(z)=int F(y)exp(z y) dy. For the integrand in its
inverse the factor exp((4/7)log T/W) in F* cancels against
(p p')^(-1/W) on Jp. More precisely
 |F*(z)| exp(-(4/7)log T/W)
       <<_A min(W,1/|v|) (1+|v|)^(-A),
by the width of I+, interval integration and smooth convolution;
and the ordered carrier norm just proved is actually
 O(h exp(-(4/7)log T/W)), since p p'>T^(4/7-8h).
Thus the full coefficient polynomial of (1), before the
physical taper and with psi on d, has L^2 norm by Holder
(1/3+1/12+1/12=1/2), (2), (4) and Minkowski at most
 O(h) int_R min(W,1/|v|)(1+|v|)^(-A)
   [ |zeta(1+z)| (1+log(2+W|v|))^O_k(1)
                     +(1+log L)^O_k(1) ] dv
       <<_{C,k} h W.
Indeed for |v|<=1 the zeta factor is O(min(W,1/|v|))
by the simple pole, and substitution W v gives an integrable
log power against quadratic decay. For larger v the Euler
bound O(W) alone would introduce spurious logs; use instead
the elementary O(log(2+|v|)) bound by truncation at 2+|v|
with the integral remainder. The x=1 cost is polylogarithmic
in L and absorbed by W.

Finally transfer to the physical tapered shell as in VHW
section 1, using this finite coefficient polynomial in place
of zeta(s) C(s). Smooth interpolation and nonstationary tails
are harmless: the polynomial length is X^(1+o(1)), coefficients
X^o(1) by the elementary divisor bound, and the taper support
is unchanged. Plancherel in the additive and logarithmic
variables costs X/T times the integral of the squared modulus
on T/L^4<=|t|<=100T plus a power-saving error. The doubled
height lengths sum geometrically. We have proved
          O(X h^2 W^2)=O_K(X L)
because h^4 L=K^4. This proves the asserted removal, in
particular for the actual three-prime slice m=d.

The proof does not permit k to grow without tracking its costs,
nor r of arbitrary size. The remaining physical sums still
contain the cases where m has no such dominant prime and the
longer or higher-multiplicity complementary factors.

