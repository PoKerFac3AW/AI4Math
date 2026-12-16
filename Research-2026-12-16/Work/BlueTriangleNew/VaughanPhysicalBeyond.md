# A physical Type II mean-square bound past the square-root threshold

This continues VaughanPhysicalEnergy. It treats a fixed center K, no RH
or conjectural prime statistics. We retain the full mixture of Lambda
blocks from the outset. It is a paper proof conditional only on the
cited published trilinear Kloosterman theorem, not Lean verification.

## Statement

Use the setup of section 1 of VaughanPhysicalEnergy: U averaged with
logarithmic measure between U0 and U1 with fixed power separation,
R0>max(U1,V), r in I subset [R0,R1], J=1+log(R1/R0), Y=U1 R1,
K^delta<=M<=K^(1-delta), H=K/M. Suppose for fixed eta>0
  sqrt K < Y <= M^(17/33-eta).
Then
  integral_{M<=|m|<=2M} |S_{T_I}(m)|^2 dm/M << K J.                  (1)
This extends the range Y<=sqrt K in the prior note. In particular
H=K^.02, U0=K^.12, U1=K^.17, R0=K^.27, R1=K^.334 gives Y=K^.504,
whereas the exponent (17/33)*.98 is .504848... . For any two
admissible inputs the actual signed shell B is therefore bounded by
K sqrt(J J'), at most O(K log K). This treats a genuine Type II
subinterval, not the complete Type II convolution or the sharp triangle.

## 1. Physical expansion

Take a real nonnegative smooth weight phi supported away from 0 on a
fixed compact set, >=1 on 1<=|t|<=2. Write
 W(u)=integral phi(t) exp(2 pi i t u) dt.
Recall alpha=lambda*Lambda_I and T_I(n)=-(alpha*1)(n) on the support.
Let c=alpha*1. Expand the smooth majorant of (1) as
 sum_{n,n'} c(n)c(n') b(n/K) conjugate(b(n'/K)) W((n-n')/H).
Here alpha,c are real. Replace the product of b weights by F(n/K)
with F=|b|^2. This costs O(K^epsilon H^2): use the Lipschitz bound
|n-n'|/K, the first absolute moment of W at scale H and c(n)<<K^epsilon
on polynomial scales, truncating beyond |n-n'|>H K^epsilon with rapid
tails. The same tails permit unrestricted integer free variables after
expansion into divisors because F stays inside (0,1). In fact
M>K^(33/34), so H<K^(1/34).

Write n=d x, n'=e y, d=g i, e=g j, (i,j)=1.
For n-n'=g l the restriction is x=l inverse(i) mod j. Poisson on
this progression gives the exact expression for the frozen sum
 K sum_{d,e<=Y} alpha(d)alpha(e)/[d,e]
    sum_{l,D in Z} W(g l/H) Fhat(K D/[d,e]) e0(l D inverse(i)/j),     (2)
where e0(u)=exp(2 pi i u), Fhat uses the negative sign.

## 2. The two zero contributions

All l=0 together constitute the exact physical diagonal, bounded by
 C sum_{n<=K} |c(n)|^2 << K J.
To justify this, let z(m)=sum_{d|m}lambda(d). For X>=K/R1 the identity
 sum_{m<=X}|z(m)|^2 = X Q(lambda)+O(U1^2) << X/L
follows by expanding floors and VaughanSharpEnergy section 3. Indeed
U1^2 R1=U1 Y<=Y^(3/2)<=K^(17/22), as U1<R0. Each n<=K has only
O_delta0(1) prime powers r>=R0 dividing it with distinct bases of
size >=K^(delta0/2); the exponent range at each such base is bounded.
A simpler uniform treatment of ALL powers is as follows. For prime r
there are O_delta0(1) possibilities at any n. By Cauchy their cost is
 << (K/L) sum_{p in I} log^2 p/p << K J.
For higher powers p^a>=R0, the number of n<=K divisible by any such
power is O(K/sqrt(R0)) by the reciprocal tail. Their contribution
uses |c(n)|, |z(n)| and the divisor bound, hence is power saving.
This latter argument covers small bases with many possible exponents.

For D=0 and l nonzero set h(g)=sum_{l nonzero} W(gl/H).
We have |h(g)|<<1 uniformly: when g>=H sum by decay, and when
g<=H add the zero term and apply Poisson to get
 (H/g) sum_k phi(k H/g), bounded since phi(0)=0 and its support
is fixed compact. Expand g h(g)=sum_{v|g} J_h(v) by inversion;
|J_h(v)|<=C sigma_1(v), the sum of positive divisors. Thus this
part of (2) costs
 << K sum_v sigma_1(v) |C_v|^2 << K J,
where C_v=sum_{v|d} alpha(d)/d. For clarity the proof of (4) of
VaughanPhysicalEnergy works with sigma_1 replacing v: the prime
part is bounded by the same factorization with sigma_1(lp)=
sigma_1(l)(p+1), and sum_{l<=U1} sigma_1(l)/phi_E(l)^2 << L
by the squarefree divisor expansion with factors 1+O(1/p)
after extracting 1/l. Higher powers incur only a divisor loss.

## 3. The genuine nonzero determinant

Let s>0 be sufficiently small relative to eta and delta. For fixed g
group i,j in doubled blocks A,B respectively, arranging A<=B up to
swapping (or retain max and min in what follows). The nonzero l,D
in (2) may be restricted to
 |l|<=K^s H/g,   |D|<=C K^s g A B/K,
with arbitrary power savings by Schwartz decay. Consequently
 1<= |lD| <= C K^(2s) A B/M.
The summands with no such integers disappear. Both i,j are large
on the surviving blocks, since max(A,B)<=Y and AB>>M K^(-2s).
Separate Fhat(K D/(g i j)) times AB/(ij) in i/A,j/B by a smooth
Fourier expansion on a larger fixed rectangle. Every scaled derivative
is bounded uniformly even for large D by Schwartz decay; mode constants
are summable uniformly in D. Hard restrictions g i,g j<=Y remain
on their individual coefficients. No swap of the inverse in (2)
is needed: the trilinear estimate below uses symmetric length bounds.

For each mode and sign combine the integer products lD into a single
variable of dyadic size X. Its coefficient is bounded by K^epsilon times
a rapidly decreasing mode factor by the divisor bound. This use of
products is possible because the absolute square has no center phase
e0(-m). In the original signed product a frequency near K would remain.
Apply Bettin--Chandee, Trilinear forms with Kloosterman fractions,
Theorem 1, https://arxiv.org/pdf/1502.00769, page 2, multiplier +/-1.
The three norms cost K^epsilon sqrt(ABX), the correction
(1+X/(AB))^(1/2) is bounded. Restoring K/(gAB) in (2) yields at most
 K^(1+epsilon)/g times
   [ X^(17/20) (AB)^(-3/20) B^(1/4) + X A^(-1/8) ].
Here B denotes the larger, A the smaller length. Since X<<K^(2s)AB/M,
the bracket is bounded by
 C K^(2s) [ Y^(33/20) M^(-17/20) + Y^(15/8)/M ].
The first term saves a power by the stated margin, the second because
(17/33)(15/8)=255/264<1. Choose s then epsilon small enough.
The harmonic sum over g and the logarithmic block counts are harmless.
This proves (1).

## Limits

The gain applies to the real arithmetic local energy, even though its
full Mellin norm can be a logarithm larger. The estimate uses no
independence between prime blocks. The top determinant bound stops when
Y reaches M^(17/33), and there are still longer multipliers in the
full convolution. No extrapolation to those or to hard U is made.
