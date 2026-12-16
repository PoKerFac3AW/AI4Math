# Simultaneous arithmetic centering on both reflected halves, and the exact closing-edge term

Paper theorem. Ordinary RH suffices; a separate power-saving version
under Dirichlet GRH is given below. Let N be a large integer, q any divisor
of N (in particular the entire radical, or q=N), c=q/phi(q),
 f(n)=Lambda(n)-1,    g(n)=1_{(n,q)=1}(Lambda(n)-c).
Write M=floor((N-1)/2), and put
 J(u)=sum_{x,z=1}^M sign(z-x) u(x) u(N-z),   sign(0)=0,
 A_u(N)=sum_{a,b>=1, a+b<=N} u(a)u(b).
For each fixed A>0, uniformly in every q|N,
 J(f)=J(g)+O_A(N/log^A N),                                                (1)
 A_f(N)=A_g(N)+(c-1)N/2+O_A(N/log^A N).                                    (2)
The logarithmic constants using Siegel-Walfisz are ineffective. If
Dirichlet GRH is assumed, replace both errors by O_epsilon(N^(5/6+epsilon)).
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

For ordinary RH use (5) for r>N^(2/3). For N^.01<r<=N^(2/3)
the additive coefficients of S_r off zero have modulus
O(1/min(a,r-a)), 1<=a<r, by summing a geometric derivative,
and constant coefficient zero. Those with reduced denominator s|r
have total modulus O((s/r) log(2s)). For s<=N^.005 their total
contribution by Chebyshev is O(N^.995 tau(r) lambda). For larger s
apply the classical Vaughan estimate
 |sum_{n<=N} Lambda(n) e(an/r)| << (N/sqrt s + sqrt(Ns) + N^.8) lambda^4
(see Tao https://arxiv.org/pdf/1201.6656 §1). This gives a fixed
power saving after all divisor sums. It remains to estimate r<=N^.01.

## 3. Small periods, including possible exceptional characters

Put Q=N^.01. For primitive odd characters one has
 sum_{d<=Q} sum_{chi primitive odd mod d} |psi(N,chi)| << N.              (6)
Here psi(N,chi)=sum_{n<=N} Lambda(n)chi(n). For clarity we prove (6)
rather than assuming a characterwise assertion at growing modulus.
Smooth the sharp positive sum with a smooth function supported on
[3/2,N], equal to one on [2,N-N^.94], with fixed lower transition
and derivatives O_j(N^(-.94j)) in the upper transition. The total
error over all characters is O(Q^2 N^.94 lambda). In the primitive
explicit formula the trivial zeros cost O(1) per character by the
lower support, and no pole occurs. This formula follows by Mellin
inversion of -L'/L and shifting past the trivial zeros on successive
left lines, as in GRHAdaptiveArcs §1; this identity needs no GRH.
For nontrivial zeros rho=beta+i gamma the transform is bounded by
O(N^beta) for beta>4/5, by O(N^.8) for beta<=4/5 (integrate x^(-.2)
on the support), and by O_j(N^(1+.06j) |gamma|^(-j)) at large height
after j integrations in log x. Thus above T=N^.1 the total is
O_j(Q^2 N^(1+.06j) T^(1-j) lambda) by unit counts; take j=12.
Below T the beta<=4/5 portion costs O(Q^2 T lambda N^.8).
For beta>4/5 use Jutila's log-free primitive density as recorded in
Thorner-Zaman https://arxiv.org/pdf/1906.07717 (1.6):
 # {beta>sigma, |gamma|<=T} << (Q^2 T)^(2.1(1-sigma)),  sigma>=4/5.
Partition 1-beta at width 1/log N. The weighted sum of N^beta is
O(N) by the geometric series because .12 times 2.1 is less than 1.
This includes any exceptional zero and proves (6).

For the normalized coefficient
 b_r(chi)=phi(r)^(-1) sum_{a mod r, (a,r)=1} S_r(a) conjugate(chi(a)),
the primitive inducer chi* of conductor d|r gives exactly
 b_r(chi)=b_d(chi*) phi(d)/phi(r)
        prod_{p|r,p not dividing d} (1-conjugate(chi*(p))).                 (7)
Indeed the constant term vanishes for the odd character. For a multiple
R of d the first moment sum_{1<=a<=R} a conjugate(chi*(a)) divided
by R is independent of R, by splitting into complete periods. Inclusion
and exclusion at the extra primes proves (7).
For fixed d|q, summing (7) over squarefree r|q divisible by d costs
at most
 |b_d(chi*)| prod_{p|q}(1+2/(p-1)) <= c^2 |b_d(chi*)|.
Moreover |b_d(chi*)|<<sqrt d log(2d)/phi(d)<<d^(-1/3)
by Polya-Vinogradov and partial summation, enlarging constants for
small d. Replacing induced psi by primitive psi costs O(lambda^2)
per pair; even O(Q^2 lambda^2) is affordable. Nonunits likewise cost
O(Q lambda^2). Therefore for d>lambda^B equation (6) bounds the
absolute sum of (4) in these small periods by O(c^3 lambda^(-B/3) N),
apart from the stated errors. Choose B=6(A+2), using c<<log(2lambda).
For d<=lambda^B the classical Siegel-Walfisz theorem gives
|psi(N,chi*)|<<_{B,D} N lambda^(-D) for every fixed D; choose
D>A+2B+4. All primitive characters here are odd and nonprincipal.
This proves the asserted O_A(N/log^A N) for (4), and completes (1)-(2).

There is no conclusion here that J(g) is small. In particular for
N a power of two the surviving odd inputs still contain all odd primes,
with their local mean subtracted; the two-sided reduction is not an
argument treating the prime values themselves as periodic.
