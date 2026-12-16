# Keeping the prime-power sign at the zeros: two-sided obstruction

This is an ordinary-RH paper estimate for the actual averaged Vaughan
inputs. It is a lower bound on the sampled norm BEFORE the final physical
transfer. It is not a lower bound for the physical shell energy, the signed
triangle, or the contribution of any set of zeros to that triangle.

Use the notation of VaughanLongCofactor with a fixed eta>0 and
 U1<=min(M^(1/2-eta),H^(1/2)), L=log K, K^delta<=M<=K^(1-delta).
Let W0 be smooth on the positive axis, 0 for x<=1 and 1 for x>=2,
and put Ymax=M U1 H^(1/4). Define
 P_long(t)=sum_y z(y) y^(-1/2-it) W0(y/M) (1-W0(y/Ymax)).
Then for any fixed 0<c<C,
 sum_{cM<=gamma<=CM} |P_long(gamma)|^2 asymp M L.                       (1)
The omitted y>Ymax part has negligible physical transform by section 1
of VaughanLongCofactor. Thus (1) tests the actual aggregated long part.
The conclusion uses the negative prime-power term of Guinand-Weil,
not a separated-zero heuristic. No Lean verification is claimed.

## 1. Signed sampling on a rational box

Let R consist of reduced fractions a/b with 1<=a<=A,1<=b<=B,
AB<=M^(1-epsilon), epsilon fixed positive, and set
 Q(t)=sum_{x in R} c_x x^(it),  D=sum |c_x|^2.
Then, with constants allowed to depend on c,C,epsilon,
  sum_{cM<=gamma<=CM} |Q(gamma)|^2 asymp M log(M) D.                    (2)
Zero coefficients are allowed. To see the lower bound, write v=t/M,
v0=(c+C)/2, and use the sign minorant
 W(t)=(v-c)(C-v)(v^2+1/(4M^2)) sinc(F(v-v0))^12,
where sinc(x)=sin(x)/x and F is a sufficiently large fixed constant.
This is nonpositive off the interval and bounded above on it. Its
integral I is comparable to M and positive by concentration near v0
as F increases. The poles at +/-i/2 are annihilated. For an upper
majorant use a suitable constant times
 (v^2+1/(4M^2)) sinc(f v)^12
with small fixed f>0. Both weights have angular Fourier support
[-O(1/M),O(1/M)]. The test W(t) Q(t) conjugate(Q(conjugate(t)))
meets the conditions of Guinand-Weil (Carneiro and Chirre, Lemma 4,
https://arxiv.org/pdf/1702.04099, as in VaughanExtremeTail).

Distinct rational frequencies differ by at least a constant times 1/(AB);
the same holds for log(kx/x') unless kx=x', since a'b<=AB is an integer
and so is kab'. Thus the gamma-factor contribution from log M is exactly
I log(M) D/(2 pi). The archimedean error is O(M D): the absolute value
of W times 1+|log((1+|t|)/M)| is bounded by O((1+|v|)^(-4)), using its
quadratic factor near zero. Majorize by a constant times sinc(v)^4 and
its two translates by +/-pi/2 added together, whose Fourier support in
t also lies inside [-O(1/M),O(1/M)], so only the diagonal contributes.
This uses the usual digamma estimate on Re s=1/4.

The signed prime term is exactly -I/(2 pi) times
  2 Re sum_{x,k: kx in R, k>=2} Lambda(k) c_x conjugate(c_{kx})/sqrt(k).
Its modulus before the factor I/(2 pi) is at most
                  (log A+log B+O(1)) D.                                 (3)
Indeed, set x=a/b, k=p^j, g=(b,k), q=k/g, so kx=(a q)/(b/g) reduced.
Charge the source |c_x|^2/q and target |c_{kx}|^2/g using 2ab<=a^2+b^2
after the indicated rescaling. At a given source the cases q=1 cost
at most log b; for q>1, k=q p^ord_p(b) is determined by q, and
q<=A/a. Thus their cost is at most sum_{q<=A/a} Lambda(q)/q
=log(A/a)+O(1), from the factorial identity and Chebyshev.
At a fixed target a/b in lowest terms the cases g=1 cost at most log a;
when g>1, k=g p^ord_p(a) is determined by g and g<=B/b. Their cost
is at most log(B/b)+O(1). Summing the charges at the same vertex gives
(3). This argument includes prime powers crossing through both numerator
and denominator. Equations (2)-(3) now follow since log(AB)<=(1-epsilon)
log M. In particular no choice of signed coefficients in this box
can extract another logarithm just by using the prime term.

## 2. Reassembling the actual long cofactor polynomial

For cM<=t<=CM, apply the Poisson analysis in VaughanLongCofactor on
a smooth dyadic partition of W0(y/M)(1-W0(y/Ymax)). Keep the leading
stationary phase term. For a block psi(y/Y) the stationary point in
x=y/Y is x0=t d/(2 pi k Y), for k>0, y=dj. Multiplying its amplitude
 sqrt(2 pi/t) sqrt(x0) psi(x0)
by Y^(1/2-it)/d and the stationary phase factor gives
  Omega(t) (k/d)^(it) psi(x0) / sqrt(k d),
where Omega(t)=exp(i pi/4+i t(1-log(t/(2 pi)))) has modulus one and
is COMMON to all blocks. The error per block summed absolutely in d,k
is O(U1/sqrt(Y M)) plus rapid tails: use the uniform O(M^(-3/2))
stationary phase remainder, O(Md/Y) terms per d on the cutoff, and
|lambda(d)|<=1. Their total is O(U1/M) since Y starts comparable to M.
The high cutoff is 1 at all stationary points since t d/(2 pi k)
is O(M U1)=o(Ymax). Grouping reduced fractions gives

 P_long(t)=Omega(t) sum_{(a,b)=1,b<=U1} sqrt(b/a) F_b
               (a/b)^(it) W0(t b/(2 pi a M)) + O(U1/M).                (4)

Replace W0 here by 1_{a<=b}. The difference is confined to a/b in
a fixed compact positive interval. Its sampled squared norm is O(M):
separate t/M and a/b smoothly as in VaughanLongCofactor (the fixed
sharp indicator is absorbed into the coefficients), use (2) with
A=O(U1), B=U1, and sum_b b |F_b|^2 << 1/L. More explicitly, multiply
both terms of their difference by a smooth cutoff equal to one on that
compact interval, then expand only the smooth two-variable part.
The pointwise remainder in (4) also costs o(M) in squared sampled norm.

## 3. The main polynomial cannot be small

For the sharp replacement the coefficient mass is
 D0=sum_{b<=U1} b |F_b|^2 sum_{a<=b,(a,b)=1} 1/a.
It is O(1) by sum b |F_b|^2 << 1/L. It is also bounded below by a
positive constant. First sum_{b<=U1} mu(b) F_b=lambda(1)=1 by inversion.
Since |F_b|<<1/(phi(b) L) and sum_{b<=X} 1/phi(b)<<log(2X),
a sufficiently small fixed xi>0 ensures
 |sum_{K^xi<b<=U1} mu(b) F_b|>=1/2
for all large K. Hence sum_{b>K^xi} phi(b) |F_b|^2 >> 1/L by Cauchy.
Also the harmonic sum up to b is at most
 (b/phi(b)) sum_{a<=b,(a,b)=1} 1/a,
by separating off factors supported on primes dividing b and extending
their reciprocal sum to the whole Euler product. Therefore D0>>1.
Apply (2) with A=B=U1 and use the reverse triangle inequality against
the O(sqrt M) sampled error in (4). This proves (1).

## 4. Comparison and implication

For an ordinary polynomial on y<=X<=M^(1-epsilon), (2) holds with
A=X,B=1 after conjugation. For example, if U1<=M^alpha, alpha<beta<1,
the coefficients z(y)/sqrt(y) on U1<y<=M^beta also have squared mass
comparable to 1: VaughanLocalTail gives the upper bound, and primes
M^alpha<p<=M^beta have z(p)=1, giving the lower bound by Mertens.
Hence the same obstruction already occurs on this shorter part.
The two separate lower bounds cannot be combined as lower bounds on
their signed sum. A successful argument must improve the physical
Gram step or exploit mixed phases instead of reducing the sampled
second moment by the single-prime-power correction.
