# Upper cofactor blocks via rational zero sampling

Under ordinary RH choose U0,U1 as in VaughanWholeFirst with
 U1 <= min(M^(1/2), H^(1/2)), H=K/M, V=1.
This is possible with fixed power gaps on every interior power shell.
Use a smooth dyadic resolution psi(y/Y) in y=n/r, psi compact in
(1/2,2), and write

 T_Y(n)=-sum_{y r=n, y>1} z(y) psi(y/Y) Lambda(r).

These resolve T exactly since Lambda(1)=0. For every Y one has
                  E(T_Y) << K log K.                                  (1)
Here the estimate is uniform for a fixed smooth shape psi. In particular
it now includes the y>=M regime on the same shell. For these parameters
the first term lambda*log-1 has negligible shell transform by Poisson,
since U1/H<=H^(-1/2). So the signed problem reduces to summing the
products B(T_Y,T_Z) with all individual input energies bounded by (1).
It is essential that (1) is a per-block statement, not a complete bound
for the sum of those signed products.

## 1. Removing the empty and very long ranges

For 2Y<=M use VaughanLocalTail and VaughanExtremeTail. For
Y>M U1 H^(1/4), open z(y)=sum_{d|y} lambda(d), y=dj. The smooth j sum
has length Y/d >= M H^(1/4) and additive frequency m r d/K of absolute
size comparable to M/(Y/d) on its support, since r Y comparable to K.
Thus the zero Poisson peak is away by scaled distance comparable with
M, and every other peak farther by at least a constant times Y/d.
The full sum is rapidly small, including after the polynomial number
of outer summations. In the remaining range M/2<=Y<=M U1 H^(1/4),
we have K/y >> H^(1/4), sufficient for the explicit formula transfer
of VaughanExtremeTail section 3. It gives
 E(T_Y) << (K L/M) sum_{cM<=|gamma|<=CM} |P(gamma)|^2 + O(K^-10),
 P(t)=sum_y z(y) psi(y/Y) y^(-1/2-it).
We must prove a bound O(M) for this ordinate sum.

## 2. Poisson in the complementary free variable

For t positive in [cM,CM], Poisson on j in y=dj gives exactly
 P(t)=Y^(1/2-it) sum_{d<=U1} lambda(d)/d sum_{k in Z}
    integral psi(x)x^(-1/2) exp(i(2 pi kY x/d-t log x)) dx.
For negative t reverse the sign of k or use conjugation. Put
u=t/M, v=kY/(d M). Except on a fixed compact positive v interval,
integration by parts costs O_A((M+|k|Y/d)^(-A)) per term. Multiply
by a smooth v cutoff one near all stationary points. Inside its support
the integral is

 M^(-1/2) exp(i t(1-log(u/(2 pi))+log v)) A_M(u,v),

where A_M is smooth with uniformly bounded scaled derivatives of every
fixed order. Indeed the critical point x0=u/(2 pi v) is nondegenerate;
after x=x0 w the residual phase is M u(w-1-log w), independent of v.
The smooth coordinate sign(w-1)sqrt(2(w-1-log w)) makes it quadratic,
and differentiating in u only inserts powers of M times corresponding
quadratic vanishing factors. Equivalently integrate the Fourier transform
of the compact amplitude against the exact Gaussian transform.
All parameters range over fixed compact positive intervals.

Write k/d=a/b in lowest terms. The common phase depending only on t,Y,M
has modulus one. Group before estimating: sum_{b|d} lambda(d)/d=F_b.
A smooth Fourier expansion of A_M on a larger fixed box with compact
u,v cutoffs gives absolutely summable mode weights, uniformly in M.
For each mode, after discarding a unit factor in u, we need the
ordinate norm of a polynomial with frequencies log(a/b) and coefficients
 c_{a/b}=sqrt(Y/M) F_b times a bounded factor depending on a/b.
Only b<=U1 and a/b comparable to M/Y occur. There are O(b M/Y)
numerators per b, as any nonempty range has b M/Y bounded below.
Consequently
  sum |c_{a/b}|^2 << sum_{b<=U1} b |F_b|^2 << 1/L
by VaughanPhysicalEnergy section 3.

## 3. The sampling estimate on rational frequencies

Apply the proof of (2) in VaughanExtremeTail to these rational
frequencies, with epsilon in the bandlimited test chosen sufficiently
small in terms of the fixed v interval. Indeed a<=C0 b M/Y<=2 C0 b
and b<=U1, so for distinct fractions a/b and a'/b' the positive
integers a b',a' b are O(M). Likewise if k a b' differs from a' b
for any positive integer k, their log ratio has modulus at least
c0/M for a fixed c0>0, since a' b=O(M). The archimedean majorant
therefore gives only the diagonal as before, and in the prime sum only
exact equalities k a/b=a'/b' occur. Such k are bounded by a fixed
constant from the common ratio window. For each k the map x -> k x
is injective; Cauchy bounds its contribution by O(M sum |c|^2).
This gives the same bound O(M L sum |c|^2) for the sampled norm squared.
Sum the norms with the uniform Fourier weights, proving (1).

## 4. Limitation

The signed total contains O(L^2) block pairs. Even on the diagonal
of that block partition, O(L) times (1) would give O(K L^2) per shell.
The absence of an uncontrolled single block does not prove the needed
cancellation between or inside those blocks. The estimates above are
paper results, not Lean verifications.
