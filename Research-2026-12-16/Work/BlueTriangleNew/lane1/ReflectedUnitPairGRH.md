# Simultaneous arithmetic centering on both reflected halves, and the exact closing-edge term

Paper theorem. This short version uses Dirichlet GRH throughout. Let N be a large integer, q any divisor
of N (in particular the entire radical, or q=N), c=q/phi(q),
 f(n)=Lambda(n)-1,    g(n)=1_{(n,q)=1}(Lambda(n)-c).
Write M=floor((N-1)/2), and put
 J(u)=sum_{x,z=1}^M sign(z-x) u(x) u(N-z),   sign(0)=0,
 A_u(N)=sum_{a,b>=1, a+b<=N} u(a)u(b).
For each fixed epsilon>0, uniformly in every q|N,
 J(f)=J(g)+O_epsilon(N^(5/6+epsilon)),                                                (1)
 A_f(N)=A_g(N)+(c-1)N/2+O_epsilon(N^(5/6+epsilon)).                                    (2)
This is a simultaneous removal of the full local periodic bias and of
all nonunit inputs, not a proof of cancellation of the remaining
unit-unit correlation. At the original N log^2 N tolerance even the
explicit edge term is affordable. Its sign in (2) is for full boundary.

## 1. The cross terms combine into one full-period prime statistic

The case q=1 is immediate. For q>1 put
 d(n)=c 1_{(n,q)=1}-1,   h=f-d,   D(z)=sum_{1<=n<=z} d(n).
Use the odd sawtooth S_r(n)=1/2-{n/r} off r|n, and 0 on r|n. Then
 D(z)=-c sum_{r|q} mu(r){z/r},
 D(z)+D(z-1)=1+2c sum_{r|q} mu(r) S_r(z).                                (3)
Indeed sum_{r|q}mu(r)=0, c sum mu(r)/r=1. We have D(N)=0, d(N)=-1,
d(N-z)=d(z), and 2D(M)=1-1_{2|N} d(N/2). In particular D(M)=O(1+c).
The sign kernel gives J(d)=0 by antisymmetry. Its pairing against d on
one side has weight D(z)+D(z-1)-D(M); exchanging x,z negates that weight
for the other cross term. Thus
 J(f)-J(h) = sum_{z<=M} (f(N-z)-f(z)) [1-D(M)+2c sum_{r|q}mu(r)S_r(z)].
By RH the constant term costs O((1+c)sqrt N log^2 N). Since r|N,
S_r(N-z)=-S_r(z), and both the midpoint if integral and n=N have
zero sawtooth. The remaining term is **exactly**
  -2c sum_{r|q} mu(r) U_r,    U_r=sum_{n<=N} Lambda(n) S_r(n),             (4)
as the unweighted sawtooth has zero sum. This uses both reflected
cross terms before taking absolute values.

For the closed triangle let B*(u,v) use the same ordered sum with
weight 1/2 instead of 1 on a+b=N. For 1<=n<N,
 sum_{b<=N-n}^* d(b)=1-D(n-1)-d(n)/2=1/2-c sum_{r|q}mu(r) S_r(n).
This follows by reflecting the last n entries of the period including
d(N)=-1. Consequently B*(d,d)=1/2 by reflection of the sawtooth and
sum_{n<N}d(n)=1. Also 2B*(f,d)=sum_{n<N} f(n)-2c sum mu(r)U_r.
To restore the missing half boundary in A_f-A_h add
 sum_{n<N} f(n)d(n) - (1/2)sum_{n<N}d(n)^2.
The two sums are respectively
 (c-1)N+O((1+c)sqrt N log^2 N),     (c-1)N-1.
Indeed only prime powers at primes dividing q differ in Lambda(n)d(n)
from (c-1)Lambda(n); their Lambda mass is O(log^2 N), and the average
of d^2 on each period is c-1. This proves the indicated edge sign.

Finally h-g is Lambda on nonunits, of total mass O(log^2 N). Every
interval sum of h or g is O(sqrt N log^2 N+c tau(q)+log^2 N) by RH
and (3)'s first identity. Pairing h-g against either sequence in the
two forms therefore costs O_epsilon(N^(1/2+epsilon)). No sum of
absolute values of the entire second sequence is used.

## 2. Two elementary complementary estimates

Let lambda=log(2N). Always
 |U_r| << sqrt N lambda^2 (1+N/r)                                         (5)
under RH by bounded variation, since the sawtooth has variation
O(1+N/r) on [1,N] and the constant sequence cancels. Alternatively,
on units modulo r decompose the odd sawtooth into odd multiplicative
characters. The normalized coefficients have squared sum at most 1
by Parseval, and imposing units on Lambda costs O(lambda^2).
Under Dirichlet GRH all nonprincipal sums are O(sqrt N lambda^2),
so |U_r| << sqrt(Nr) lambda^2. Combining with (5) at r=N^(2/3)
and using c,tau(q)<<_epsilon N^epsilon gives the stated power bound.

