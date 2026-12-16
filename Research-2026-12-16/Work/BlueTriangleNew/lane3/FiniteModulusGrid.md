# A shared finite grid of real line-one magnitudes for the original triangle

Paper estimate under ordinary RH. This is a *finite*, deterministic
deconvolution for the original prime polynomial. It uses no cofactor
dilations, no independence and no Dirichlet GRH. The remaining quadratic
test in (4) is sufficient, not proved.

Let N be the actual triangle size, L=log N, K=ceil(exp(12) N), D=log K,
h=2 pi/(8D), and T=2N/L^2. For v nonzero write
 F(v) = log |zeta(1+iv)| - integral_2^infty cos(v log x) dx/(x log x).
Use the continuous value at 0 (Euler's constant + log log 2). Thus only
real magnitudes at the sampled heights enter, not complex arguments.

## 1. A window with a finite accurate stencil

Choose a fixed smooth step H, zero through 0, one from 1, in [0,1].
Put m=ceil(D), and let kappa be the m-fold additive convolution of the
uniform probability density on [-1/(8m),1/(8m)]. Write
 W0(u)=exp(u/4) H(2(10.75-u)) H(2(u+10.75+2 log L)),
 W=W0*kappa,    G(y)=y exp(y/2) W(y-L),
 w(r)=(1/(2 pi)) integral G(y) exp(iry) dy.
Then W has support in [-11-2 log L,11], with all its fixed derivative
L1 norms bounded independently of N, even after multiplication by u.
It is bounded below by a constant times exp(u/4) throughout
[-10-2 log L,10]. All arguments in lane1/SingleLineWindow thus apply:
the lower bound, not exact equality, is used in its weighted Plancherel
step, and the multiplication by u will serve the derivative test below.
The frequencies of G lie strictly between D/2 and D. In particular the
prime interval is the original sqrt(K)<p<=K.

With an absolute sufficiently large C and J=ceil(C D/h), set
 Z_j = 2h sum_{|k|<=J} w(kh) F((j+k)h).
Uniformly for |t|<=T+h (including t=jh in this range),
 2h sum_{|k|<=J} w(kh) F(t+kh)
   = sum_{n>=2} Lambda(n) n^(-1/2-it) W(log(n/N))
       - integral_2^infty x^(-1/2-it) W(log(x/N))dx + O(K^(-1)).         (1)
Restricting the sum to primes changes it by O(1) uniformly, by Chebyshev
on log-unit intervals as in SingleLineWindow. No input about the small
primes is required in this implementation: all lower frequencies are
annihilated before truncating the stencil. To remove the higher powers
to accuracy K^(-1), one may explicitly subtract their finite contribution
on the displayed support instead. The compensated prime-only expression
on the right will be called R(t).

## 2. Aliases and the logarithmic singularity

Use the real signed measure dE(x)=sum Lambda(n) delta_n(dx)-dx on [2,infty),
including n=2. Partial summation with the classical RH bound
 E([2,X]) << sqrt(X) log^2(2X)
shows
 |integral_{[Y,infty)} x^(-1-iv)dE(x)/log x|
       << (1+|v|) Y^(-1/2) log(2Y)      (Y>=2).                         (2)
This holds at either endpoint convention and uniformly with 1 replaced
by 1+epsilon for 0<=epsilon<=1. Consequently F(v) is the real part of
the full centered integral: begin with the absolutely convergent Euler
logarithm at 1+epsilon and use (2) to pass to the boundary. For v nonzero
the continuous term converges by Dirichlet's test; at zero the combined
value follows by continuity or the elementary cosine-integral expansion.
In particular |F(v)| << 1+|v|. There is no logarithmic pole in a sample
near zero.

Poisson summation gives the exact periodization
 h sum_{k in Z} w(kh) exp(-ikh y)=sum_{a in Z} G(y+8Da).
First truncate the centered measure to [2,K^6]. For y=log x in this range
the right side equals G(y), and at -y it equals zero: 8D-y>=2D.
In 2F the two exponentials have coefficient one each. Thus the infinite
stencil applied to the truncated measure gives exactly the main terms
in (1), with no conjugate image. This argument is on compact measure
support, where all exchanges are absolute. On restoring the discarded
tail, the error is at most
 O(K^(-3) D (1+T+h) h sum_k (1+|kh|)|w(kh)|)
      << K^(-3) D (1+T+h) sqrt(K) D << K^(-1),
by (2) and |w(r)| <<_A sqrt(K) D (1+|r|)^(-A) from fixed derivatives.
This treats all high aliases simultaneously, not by summing a conditionally
convergent Euler series termwise on the boundary.

For stencil truncation there is much better decay beyond |r|>=CD.
In w(r), factor the transform of exp(u/2)W(u) as that of exp(u/2)W0(u)
times the m identical one-box factors
 B(r)=sinh((1/2+ir)/(8m))/((1/2+ir)/(8m)).
The extra multiplier y=L+u contributes L plus a first Fourier derivative.
For |r|>=CD, |B(r)|<=16m/|r| and |B'(r)|<<1/m, the latter directly
by differentiating the box integral. The first transform and its first
derivative are O_A((1+|r|)^(-A)) independently of N. Hence for C fixed
sufficiently large,
 |w(r)| << sqrt(K) D (1+|r|)^(-4) (32/C)^(m-1)
         << K^(-5)(1+|r|)^(-4).
This absorbs the linear growth of F and proves (1). In particular each
Z_j uses just O(log^2 K) neighboring samples within radius O(log K).

## 3. One shared grid and the signed triangle

Uniformly on the relevant real heights one has
 |R(t)| + |(d/dt)(exp(itL)R(t))| << log(2+|t|).                         (3)
For the derivative, the same line-one explicit formula used for
SingleLineWindow applies with W(u) replaced by -iu W(u). Its Fourier
transform has uniform Schwartz bounds by the derivative norms in §1,
and the omitted higher powers still cost O(1) by the summable weights
(1+|u|)exp(u/4) on successive unit intervals to the left. The trivial
zero term is harmless since the support in x stays above sqrt(K).
The unit zero count bounds the remaining transform sum. Equivalently
use the RH compact Mellin formula for these smooth tests. It is essential
to demodulate first; the derivative of R itself carries a larger carrier.

Let A(N)=sum_{m+n<=N}(Lambda(m)-1)(Lambda(n)-1), m,n positive.
The deterministic consequence is
 |A(N)|/N << L^2 + sum_{floor(1/h)<=j<=floor(T/h)} |Z_j|^2/j.          (4)
Indeed SingleLineWindow bounds the left side by L^2 plus the integral of
|R(t)|^2 dt/t from 1 to T. For jh<=t<(j+1)h, (3) implies
 ||R(t)|-|R(jh)|| << h log(2+T) << 1.
Use (1), the O(1) prime-power bound and log(1+1/j)<=1/j; the additive
O(1) errors after squaring cost O(L) in total by (a+b)^2<=2a^2+2b^2.
The total number of distinct real samples needed for (4) is only
O(T/h+J)=O(N/log N). Negative arguments can be reflected by evenness.
If |A(N)|>=B N L^2 for sufficiently large B, the grid must therefore
contain a window with |Z_j| >> sqrt(B L). Also, since |Z_j|<<L, the sum
of 1/j over those with |Z_j|>=c sqrt(B L) is >>B for small absolute c.

Finally this method does NOT convert a pointwise upper bound on F into
the desired cancellation. The complex filter has h sum |w(kh)| of
order sqrt(K)D: the upper bound follows above, the lower bound follows
by evaluating the exact periodization at y=L and noting W(0)>>1; the
truncated tails are negligible. Thus uniform absolute sample errors
of order 1/(sqrt(K)D) suffice for an O(1) output error, but one cannot
silently assume that modest pointwise control yields this accuracy or
that the compensated quadratic sum in (4) is O(L^2).
