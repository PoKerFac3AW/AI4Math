# Small-modulus removal for the unsmoothed empirical reflection

Paper theorem, ordinary RH, not Lean. This is an averaged estimate over
auxiliary moduli for EVERY center N. No exceptional N is allowed. The
proof estimates the change in the triangle, not the final residual.

## 1. Actual sample means and the result

Let L=log(2N), theta(n)=1_{n prime} log n, z(n)=theta(n)-1 on [1,N].
Use e(x)=exp(2 pi i x), Z(alpha)=sum_{n=1}^N z(n)e(n alpha).
Write B(f,g)=sum_{u+v<=N;u,v>=1} f(u)g(v), Q_N(f)=B(f,f).
For q<=N let C_q(n)={m in [1,N]:m=n mod q} with its TRUE integer
cardinality h_q(n), and define
 z_q(n)=theta(n)-1
          - (sum_{m in C_q(n)} theta(m)/h_q(n) - Theta(N)/N).
In particular the global mean has not been discarded. Define
 R_q(N)=sum_{u=1}^N z_q(u) sum_{v<=N-u,v>=1} z_q(v).
For any integer 1<=Q<=sqrt(N L), for sufficiently large N,
 (1/Q) sum_{Q<=q<2Q} |R_q(N)-Q_N(z)| << (N+Q^2)L.                      (1)
Consequently the same upper bound holds with Q_N(z) replaced by
either the full empirical even discrepancy in EmpiricalEven.md or
the true Q_N(Lambda-1), by the O(N L) comparisons there.
In particular Q<=sqrt(N) costs O(N L); Q<=sqrt(N L) costs O(N L^2).
One need not assume q divides N, primitive residues, a Siegel-Walfisz
condition on a moving class, or any distribution law for pairs of primes.

The actual remaining signed estimate, for example with Q=floor(sqrt N),
is
 | (1/Q) sum_{Q<=q<2Q} R_q(N) | << N L^2.                               (2)
In (2) every small-modulus class of z_q has exactly the same sample
mean. This observation does not imply (2). The result above bounds
the complete removed portion, including the endpoint and self terms.

## 2. The additive large sieve and the triangular boundary

For the input we use the ordinary additive large sieve and its dual:
 sum_{t<=D} sum_{b mod t}* |Z(b/t)|^2 <= (N+D^2) sum_n |z(n)|^2,
and the transpose bound for synthesizing coefficients on these
reduced fractions. See (1.10),(1.11) in Conrey, Iwaniec, Soundararajan,
https://arxiv.org/pdf/1105.1176 . The points are distinct and spaced
at least D^(-2) modulo 1. No asymptotic sieve is being applied.
Chebyshev gives sum |z(n)|^2 << N L. As in EmpiricalEven.md under RH,
 |Z(0)|<<sqrt(N)L^2,   sum_{j=0}^N |sum_{n<=j}z(n)|^2 << N^2.            (3)

First put
 P_q(n)=(1/N) sum_{1<=a<q} Z(a/q)e(-an/q)
       =(q/N) sum_{m in C_q(n)} z(m)-Z(0)/N,
 W_q=(1/N) sum_{1<=a<q} |Z(a/q)|^2 / ||a/q||,
where ||.|| denotes distance to the nearest integer. For any f, write
F(alpha)=sum f(n)e(n alpha). A geometric sum gives the exact identity
 B(f,P_q)=(1/N) sum_{1<=a<q} Z(a/q)
        [F(0)-e(-Na/q)F(a/q)]/[e(a/q)-1].                             (4)
In particular there is a square, not an absolute square, for f=z.
The F(0) term is necessary. Since sum_{1<=a<q}1/||a/q|| <<q L,
 |B(z,P_q)| << W_q + |Z(0)| sqrt(q L W_q/N).                           (5)

Here is the weighted saving for W_q. Reducing a/q=b/t with gcd(b,t)=1
leaves weight t/min(b,t-b); the number of multiples of t in [Q,2Q)
is at most 2Q/t. Thus
 (1/Q) sum_{Q<=q<2Q} W_q
 <= (2/N) sum_{2<=t<=2Q} sum_{b mod t}* |Z(b/t)|^2/min(b,t-b)
 << (N+Q^2)L,                                                         (6)
with positive representatives. By (3),(5),(6) and Cauchy the extra
endpoint term after averaging is O(sqrt(Q(N+Q^2)) L^3), which is
O((N+Q^2)L) for the stated Q. Without the reduction count, a factor
of order Q in this step could not be afforded.

## 3. Self terms and nonintegral periods

Let V be the q-vector V_a=Z(a/q) for 1<=a<q, V_0=0.
If F is the transform of P_q, then
 ||(F(a/q))_a - V||_2 <= (q/N)||V||_2.                                (7)
Indeed, splitting 1,...,N into residues, the matrix on V is a unitary
DFT conjugate of diag(q h_j/N), where h_j is the class length.
Each eigenvalue differs from 1 by at most q/N. This proves (7) even
when N is not divisible by q. In particular ||V||_2^2<=N W_q.
By (4) the principal V component costs O(W_q); using
1/||a/q||<=q and sum 1/||a/q||<<qL, the error vector in (7) costs
 << W_q q^(3/2) sqrt(L)/N.
This factor is bounded for q<=2 sqrt(N L). Hence
 |B(P_q,P_q)| << W_q.                                                  (8)

For the exact sample means set D_q=z-z_q-P_q. On a class of length h,
D_q is (1-qh/N) times the class average of z. Jensen gives
 ||D_q||_2 <= (q/N)||z||_2 << q sqrt(L/N).                             (9)
By (3) this implies |B(z,D_q)|<<q sqrt(N L). By the trivial triangle
operator norm <=N, |B(D_q,D_q)|<<q^2 L. Finally each prefix of P_q
has modulus at most a constant times sqrt(q L W_q/N) by a geometric
sum and Cauchy. Hence
 |B(D_q,P_q)| << ||D_q||_2 sqrt(q L W_q) << q^(3/2) L sqrt(W_q/N).
After averaging using (6) each is O((N+Q^2)L). Expanding
B(z-P_q-D_q,z-P_q-D_q) and using (5),(8) proves (1).

## 4. A simultaneous family, not just a single sampled modulus

For any subset of reduced fractions alpha=b/t in (0,1) with t<=sqrt(N)/L^2,
let
 F_c(n)= (1/N) sum_alpha c_alpha Z(alpha)e(-n alpha),
 |c_alpha|<=min(1,J ||alpha||),  1<=J<=L.
Weights may be chosen after seeing z. Choose conjugate symmetry if a
real projection is desired. Then
 |Q_N(z-F_c)-Q_N(z)| << J N L.                                         (10)
Indeed the dual sieve gives ||F_c||_2<<sqrt(N L). In (4), with the
corresponding coefficients and all these frequencies, the nonzero
part for f=z or f=F_c is bounded by
  (J/N) (sum_alpha |Z(alpha)|^2)^(1/2)
          (sum_alpha |F(alpha)|^2)^(1/2) << J N L
by the forward sieve. For the endpoint part one has
 (1/N) sum_alpha |c_alpha Z(alpha)|/||alpha|| << J sqrt(N L),
by counting O(N) fractions and Cauchy. In the actual range of (10)
there are O(N/L^4) points, improving this bound to O(J sqrt(N L)/L^2).
Multiplication by |Z(0)| or by |sum_n F_c(n)| (bounded by the same
improved majorant by geometric summation) gives O(J N L) or better
for J<=L. This proves (10), including full coefficients on
||alpha||>=1/L at J=L.

For the larger range t<=sqrt(N), one sufficient extra condition is:
 (1/N) |sum_alpha c_alpha Z(alpha)/(e(alpha)-1)| <= sqrt(N)/L.          (11)
Under (11) the endpoint for f=z is O(N L). Also
 |sum_n F_c(n)| << J sqrt(N L)
by the geometric sum estimate already given. Thus for f=F_c its
endpoint is O(J N/sqrt(L)), giving (10) under (11).
Condition (11) is not automatic for arbitrary phases. Without (11)
the same proof gives O(J N L^(5/2)+J^2 N L), not (10).


## 5. Why the cited asymptotic theorem does not finish the reflection

Theorem 2.2 of the cited paper concerns a smooth bilinear form over
primitive multiplicative characters with length <=Q^(1-epsilon)
and its specific coefficient assumptions. Here for Q near sqrt N
the length is N, the kernel is a sharp triangular inequality, and the
phase in (4) involves an additive reflected square. Thus the theorem
does not justify a main-term substitution in (2). The direct
inequality (6) would already exceed the target size for Q much
larger than sqrt(N L) without additional arithmetic cancellation.
This identifies the saved part and the unresolved signed average;
it is not a proof that stronger methods cannot resolve (2).

