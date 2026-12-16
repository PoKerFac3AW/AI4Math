# Real nonlinear Euler peaks cancel in the complete signed beta form

Ordinary RH. This is a paper estimate, not Lean. In EulerModulus.md write
K large, L=1+log K, Y=sqrt K, T=K/L^2, let b be its real formula (1),
and J the signed quadratic form there with the fixed smooth cutoff w.
For any fixed real F of class C^8 near zero, F(0)=0, F'(0)=1, one has
   J(F(b)) = J(b) + O_{F,w}(sqrt K L^C)                                     (1)
for some absolute C. In particular take F(u)=exp(u)-1. Now the input is
  |zeta(1+it)| prod_{p<=Y}|1-p^(-1-it)|
      exp(-integral_Y^infty cos(t log x) dx/(x log x)) - 1,
with the continuous value at zero. Neither the complex argument of zeta
nor values at other heights are needed. More generally F'(0)=c gives
c^2 J(b) with the same error. The cancellation includes mixed terms such as
B(t) conjugate(B(t)), not merely products whose multiplicative support
is beyond K. It uses the complete signed J; no claim that nonlinearities
vanish separately on each sharp quadrant is needed. In §4 we give a
separate estimate valid directly on J_pp.

## 1. Finite dyadic Euler blocks

Use the signed measure dM on x>Y of EulerModulus §1 and
   dnu(x)=dM(x)/(x log x).
For x>Y it includes all powers of primes whose base is >Y, not every
prime power with value >Y. Uniformly for |t|<=T,
  |b(t)| << K^(-1/4)L,
  |integral_{X<x<=X'} x^(+-it) dnu(x)| << X^(-1/2)L
       for Y<=X<X'<=2X, X<=K^20.                                         (2)
The tail above K^20 is O(K^(-10)L). These are the partial summation
bounds of EulerModulus (5), with arbitrary endpoints. Also
|nu|((X,2X])<<1 by Chebyshev. Truncate at K^20, partition into O(L)
half-open doubled intervals (last one possibly shorter), and expand
each cosine as two exponentials. Errors from truncation and replacing F by
its Taylor polynomial of degree 7 contribute O(sqrt K L^C):
|W(t,s)|<<K^2 L^2 by its simplex integral and in fact
   integral_{[-T,T]^2}|W(t,s)| dt ds << K^2 L^2 sqrt T.
For the latter, Stirling and the two derivatives bound the kernel by
C K^2 L^2 (1+max(|t|,|s|))^(-3/2); for comparable opposite signs
near t+s=0 use the exponential, and elsewhere use
sqrt((1+|t|)(1+|s|))/(1+|t+s|)^(5/2) with the exponential. The Taylor
error in the product is O((K^(-1/4)L)^9); thus even K^(5/2) costs
O(K^(1/4) L^C). Constants below may depend on the bounded degrees.

It remains to bound any term of degrees r,d>=1, r+d>=3, r,d<=7.
Take indices 1..r on the t side and r+1..r+d on the s side, scales
X_i>=Y, signs epsilon_i=+1 or -1, and use x_i^(-i epsilon_i t)
or x_i^(-i epsilon_i s). Set
  U=prod_{i<=r} X_i^epsilon_i,  V=prod_{i>r} X_i^epsilon_i,
  P=prod_{i<=r} x_i^epsilon_i,  Q=prod_{i>r} x_i^epsilon_i.
Thus P/U and Q/V lie between 2^(-7) and 2^7; U,V may be below one.

## 2. Actual spatial localization and a signed operator estimate

Use the exact simplex formula
   W(t,s)=integral_{R^2} D(u,v) exp(i(tu+sv)) du dv,
   D(u,v)=e^(u+v) u v 1_{e^u+e^v<=K}.
After inserting the Euler factors and w, the two kernels at u-log P,
v-log Q are Schwartz approximate identities T phi(T h), up to fixed
normalizations; phi(h)=(2 pi)^(-1) integral w(t) exp(ith) dt.
Consequently one may insert into D smooth translates of a fixed cutoff
equal to 1 within distance 7 log 2+1 of log U, log V respectively,
vanishing beyond distance 7 log 2+2. The error is O_A(K^(-A)) for
each A by the rapid tails, ||D||_1<<K^2 L^2 and the block total
variations. In particular a term vanishes up to this error unless
U,V<=C0 K. If *all* signs are positive then P+Q>=K+sqrt K.
At least one shift must have absolute value >=1/(4 sqrt K) to
land in the simplex; since T/sqrt K grows by a power, the same
Schwartz estimate renders the term negligible. This uses the full
w kernel BEFORE splitting frequencies.

For the remaining terms let D0 be the localized D, and let f(t),g(s)
be the products of their separate block transforms times w. Put
   A=L^r prod_{i<=r} X_i^(-1/2),    B=L^d prod_{i>r} X_i^(-1/2).
By (2) the respective sup norms are O(A), O(B). We claim
  |integral D0(u,v) fcheck(u) gcheck(v) du dv|
    << L^4 UV (1+sqrt(U/V)+sqrt(V/U)) A B,                               (3)
where fcheck(u)=integral f(t) exp(itu) dt, likewise g. This estimate
retains the hard additive boundary. Split both frequencies into
|t|<=1 and dyadic absolute sizes M>=1, and similarly for s of size R.
The joint low block is immediate. For M>=R with t in a high block,
replace fcheck by the derivative of the inverse transform of f/(it)
on its block. By Plancherel this primitive has L2 norm O(A/sqrt M),
and the g block has norm O(B sqrt R), including R=1 for a low block.
Integrate by parts in u. The ordinary derivative of the smooth factors
costs O(UV L^2) on a rectangle of bounded side lengths, so the
ordinary integral costs O(UV L^2 A B sqrt(R/M)). The moving endpoint
is u=log(K-e^v). Restrict v to the part where both cutoffs are active;
the Jacobian |dv/du|=e^u/e^v is O(U/V). Cauchy in v therefore adds
at most a factor O(sqrt(U/V)) to the same estimate. This argument
uses actual integrals on the curve of the continuous block transforms;
the bound is from the injective substitution, not a trace theorem
for arbitrary two-dimensional L2 functions. For R>M interchange the
variables. At most O(L^2) frequency pairs are needed. This proves (3).

## 3. The missing power in the absolute kernel bound

We have the exact identity
   sqrt(UV) prod_i X_i^(-1/2) = prod_{epsilon_i=-1} X_i^(-1).
Thus the bound (3) is at most
   C L^(4+r+d) max(U,V) prod_{epsilon_i=-1} X_i^(-1)
      << L^(4+r+d) sqrt K,
because at least one sign is negative and U,V<=C0 K. Summing the
O(L^(r+d)) spatial choices still gives (1). The same estimate removes
negative spatial signs even in the linear-linear case; the all-positive
linear-linear case is different since P+Q need not exceed K. It is
exactly here that the proof stops. Formula (1) is not a proof of the
target just from a small uniform value of the normalized modulus.

## 4. On J_pp itself, only the true forward branch survives

Write B(t)=integral x^(-it) dnu(x), b(t)=(B(t)+B(-t))/2. With
p(t)=(1+exp(-t))^(-1) of EulerOrientation.md, we additionally have
   J_pp(b)=J_pp(B)/4 + O_w(sqrt K L^2).                                     (4)
Here J_pp(B) means the same complex square without conjugation.
Truncate at K^20 as above; the truncation error is negligible.
Write h_T(u)=(2 pi)^(-1) integral p(t) w(t/T) exp(itu) dt. It satisfies
  |h_T(u)| << min(T,1/|u|),
  |h_T(u)| <<_A exp(-2|u|) + T^(-A)(1+|u|)^(-A)   for |u|>=1.             (5)
For the first use absolute integration and bounded L1 norm of the
derivative of p(t)w(t/T). For the second integrate by parts once.
The Fourier transform of p' is O(exp(-b|u|)) for every b<pi by shifting
the contour (p' has exponential tails). Multiplying by w(t/T)
convolves this transform with a Schwartz approximate identity; split
at shift |u|/5 and take b>5/2. For the term p(t)w'(t/T)/T one must not
assume a gap at zero unless w is flat there. We therefore choose w
identically 1 near 0 in (4)-(5), as permitted in EulerModulus. Then
on the support of w' one can replace p by 1_{t>0} with exponentially
small errors also after any fixed number of derivatives; the remaining
smooth scaled transform has the stated rapid tail. In particular the
bound near zero incurs the actual O(log(2T)) L1 cost, with no pointwise
evaluation of a principal value.

For the forward input x, integrate |u|e^u |h_T(u-log x)| on u<=log K.
For |u-log x|<=1 this costs O(x log x L) and needs x<=eK.
For its exponential tail, write z=u-log x and use
e^z exp(-2|z|); when x>eK the cost is O(x log x (K/x)^2)
or smaller. The rapid T^(-A) term costs O_A(K L T^(-A)).
Integration in |nu| therefore costs O(K L) by Chebyshev and dyadic
summation. On the reflected input use h_T(u+log x) instead. The
near part now costs O(x^(-1) log x L); keeping this factor gives O(L/Y) after integration.
This gives the stated O(sqrt K L^2) in (4). The exponential tail costs O(1/Y), and the
rapid error is negligible. Multiplying the two independent bounds
majorizes the simplex integral with at least one reflected input.
This directly removes the reflected branches without any sharp
split at zero frequency, but does not remove J_pp(B) itself.

