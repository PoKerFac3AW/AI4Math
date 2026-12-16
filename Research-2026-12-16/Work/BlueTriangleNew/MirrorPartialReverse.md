# Centered physical partial coprimality, with a log-log reversal cost

Paper theorem under ordinary RH for the *original sharp* triangle.
This changes the input of BlueReverseCoprime, not its bound for the
same input: common primes above the sieve level are now retained.
No estimate of the remaining short bilinear expression is asserted.

Write L=log(2X), l=log L, fix A>0, z=L^A, take X large, and put
  F(j)=log j-tau(j),     f=Lambda-1=mu*F
with tau the divisor count and * Dirichlet convolution. Indeed
mu*log=Lambda and mu*(1*1)=1 including at j=1. For a,b positive
integers define
 P_ab(Y)=sum_{a m j + b n k <= Y, (m,n,P)=1}
              mu(m) mu(n) W(mn) F(j) F(k),                        (1)
where (m,n,P) means gcd of all three numbers, and P is the product
of a specified set Q of primes. The following choices all work:
  (i) Q={p<=z}, W(d)=prod_{p|d,p in Q} p/(p+1);
 (ii) Q={p<=z}, W(d)=prod_{p|d,p<=3} p/(p+1);
(iii) Q={5<=p<=z}, W(d)=1.
In particular (iii) has no nontrivial weights other than the original
Mobius signs and F. Do not silently remove the two small-prime
weights in (ii) while also imposing their coprimality.

For each choice there are explicit coefficients B(a,b) with
sum |B(a,b)|/(ab)^.46 << 1 uniformly in z such that, putting
  H=exp(C_A l^2/log l)
for sufficiently large C_A, we have
 S(X)=sum_{d<=H, p|d => p in Q} sum_{a,b<=L^200}
              B(a,b) P_ab(X/d) + O_A(X).                         (2)
Here S is the actual centered sharp triangle and all inequalities
retain the endpoints, with no fractional-weight rounding. In
particular the sufficient condition on the explicitly displayed
inputs of (2) is just
              |P_ab(X/d)| <<_A X L^2 / (d sqrt(ab) log z).        (3)
The log z loss is O_A(loglog X), not the log H loss obtained by
taking all integers up to H. The sieve level and W stay fixed
across all centers, including in the statement of (3).

## Exact local algebra

Use formal variables x,y for a dilation by p on the two sides.
For p in Q let r=W(p) and set
 A_p=(1-r(x+y))/((1-x)(1-y)),   C_p=A_p/(1-xy),   B_p=1/C_p.
Other primes have all factors one. Indeed in (1) the single-prime
Mobius pair is 1-r(x+y), replacing (1-x)(1-y). Thus (1) is the
double convolution of S_ab(Y)=sum_{a m+b n<=Y} f(m)f(n) with
prod A_p, acting by multiplication on a and b. Define B,C by
the products of B_p,C_p. In the absolute series norm at
|x|=|y|=p^(-.46), A_p=1-xy+O_abs(p^(-1.38)) since
  A_p-1=[(1-r)(x+y)-xy]/((1-x)(1-y)),
and 1-r<=1/p. Consequently C_p and B_p are 1+O_abs(p^(-1.38))
at large p. At the remaining primes 2r p^(-.46)<1: for 2,3 this
uses their weights when present, for all p>=5 even r=1 works.
This proves the uniform weighted absolute coefficient bound for
both products. It gives the exact identities
  P_ab(Y)=sum_{k|P} mu(k) sum_{u,v} C(u,v) S_{au,bv}(Y/k),
  S(X)=sum_{d>=1, p|d => p in Q} sum_{a,b} B(a,b) P_ab(X/d).
Only finitely many contributing dilations occur for each X.

## Truncating the inverse

By the RH window estimate as in BlueReverseCoprime section 1,
  |S_ab(Y)| << Y log^3(2Y)/sqrt(ab)      (Y>=1).
Therefore for 1<=Y<=X,
  |P_ab(Y)| << (Y/sqrt(ab)) L^3 prod_{p in Q}(1+1/p)
              << (Y/sqrt(ab)) L^3 log z.
The full harmonic mass of d is at most prod_{p<=z}(1-1/p)^(-1)
<< log z by Mertens. Thus the a,b tail costs
O(X L^3 (log z)^2 L^(-8)) by the coefficient norm.

For the d tail take rho=(log l)/(2 log z), eventually in (0,1/4).
Its harmonic mass is bounded by
 H^(-rho) prod_{p<=z}(1-p^(-1+rho))^(-1)
   <= exp(-C_A l/(2A) + O(sqrt(l) log l)).
Indeed z^rho=sqrt(l), the sum of reciprocal primes is O(log l)
for fixed A, and higher powers contribute O(1). Choosing C_A large
makes this <=L^-6, proving (2). Applying the norm and harmonic
mass bounds once more proves sufficiency of (3).

The same truncation on the forward k sum (all k|P are supported
on Q), and u,v<=L^200, gives a doubly short version of (1) with
error O_A((Y/sqrt(ab)) L^-2) uniformly in the stated Y range.
This is not an assertion that the literal m,n sums in (1) are short.

