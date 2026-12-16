# The half-grid observable: a rank test, its exact trace, and reflection at 1

This is a rigorous diagnostic on actual zeta ordinates, not a
disproof of AH. The local rank test below requires no RH. Its
translation to the known low-frequency integral is stated under
ordinary RH.

## 1. Convention and finite compression

Use Lagarias and Rodgers, arXiv:1905.12123, Conjecture 2.2.
List the positive imaginary parts of all nontrivial zeta zeros in
nondecreasing order, WITH multiplicity. Set x_j=gamma_j log(gamma_j)/(2 pi).
AH here means: for each epsilon>0 there is j0 such that for
EVERY j>=j0 the consecutive difference x_{j+1}-x_j is within
epsilon of a member of {1/2,1,3/2,...}. In particular high
multiplicities and high off-line conjugate-reflection pairs at
equal ordinate are ruled out. This definition is stronger than
having all weak limiting pair statistics on the half-grid and
does not follow from that assertion. A pairs formulation admitting
the integer zero, as in arXiv:2507.06823, is different.

Write S(v)=sin(pi v)/(pi v), S(0)=1, and
G_b(y)_{ij}=int_{-b/2}^{b/2} e((y_i-y_j)t)dt=b S(b(y_i-y_j)),
e(u)=exp(2 pi i u). As suggested by the finite compression
method of Alpoge-Furman (arXiv:2608.13637v2), keep the operator,
not only its trace. This matrix is for the real ordinates, not
a replacement of their complex Weil form off RH.

For any fixed H and fixed 0<b<=2, under AH on every block of
zeros lying in any normalized interval of length H tending to
+infinity, we have
                   lambda_max(G_b(x)) <= 2+o_H(1).              (1)
Indeed consecutive gaps eventually exceed 1/3. The at most
3H+2 coordinates differ from a translate of distinct half-integers
by O_H(sup tail gap error). At the exact lattice G_2=2I and
0<=G_b<=G_2 by integration. Entrywise perturbation gives (1)
uniformly. More quantitatively on k consecutive points with gap
errors <=eta<1/6, the difference between G_2 and 2I has off-diagonal
entries O(eta), since |sin(2 pi Delta)|<=2 pi |i-j|eta and
|Delta|>=|i-j|/3. Thus the bound persists if k eta=o(1);
no claim for arbitrary growing k at a fixed perturbation.
An eigenvalue >=2+c for some fixed H and c>0 along arbitrarily
high blocks would disprove this AH even for a zero-density
sequence of such blocks. A single pair in a fixed bounded
interval with distance bounded away from the half-grid gives
this at b=2, since its larger eigenvalue is 2+2|S(2 Delta)|.

## 2. Uniform trace and removal of the distant pairs

Take N=N(T)=#{0<gamma<=T}, M=T log T/(2 pi), y_j=gamma_j log T/(2 pi),
w(v)=4/(4+v^2). Then N/M->1. Set
 F_T(alpha)=M^(-1) sum_{i,j<=N} w(gamma_i-gamma_j)
                                          e(alpha(y_i-y_j)).
The finite unweighted identity
 (tr(G_2(y)^2)-2tr G_2(y))/(4M)
             = M^(-1) sum_{i!=j} S(2(y_i-y_j))^2
has the following exactly weighted version:
 D_T=M^(-1) sum_{i!=j} w(gamma_i-gamma_j) S(2(y_i-y_j))^2
       = int_0^2 (1-alpha/2) F_T(alpha)d alpha - N/M >=0.       (2)
Here the Fourier transform of S(2u)^2 is (1/2)(1-|alpha|/2)_+.
Termwise positivity does not involve assuming that w=1.

Under AH alone D_T tends to zero. The high y_j are uniformly
separated by a positive constant independent of T, since
dx/dgamma<=(log T+1)/(2 pi). A fixed finite initial segment,
including any coincident ordinates there, costs O(1/M) by uniform
summability of the remaining tails. For each high coordinate the
total contribution from |y_i-y_j|>H is O(1/H). The contribution
from either height below epsilon T is O(epsilon)+o(1) for fixed
epsilon by Riemann-von Mangoldt and the bounded row sums. On the
remaining pairs with |y_i-y_j|<=H we have uniformly
  (x_i-x_j)-(y_i-y_j)=O_epsilon(H/log T)
by differentiation. These are boundedly many consecutive steps,
so for i!=j their y differences approach nonzero half-integers
uniformly, at which the test vanishes. Take T to infinity first,
then H to infinity and epsilon to zero. The same argument handles
any fixed Schwartz test vanishing on the entire half-grid,
including its value at zero if the diagonal is retained.

Under RH, Montgomery's low-band estimate (same normalization as
W. Aquila, https://hexagonmath.org/pdf/2611.01021v1, Thm 2)
gives int_0^1 (1-alpha/2) F_T(alpha)d alpha -> 1/2+1/3=5/6.
The 1/2 is the half-mass of the peak at frequency zero, and
1/3 is the integral of alpha(1-alpha/2). Equivalently it suffices
to know convergence on compact subintervals of [0,1) including
the peak, together with bounded F_T on [1/2,1]. Consequently
  int_1^2 (1-alpha/2) F_T(alpha)d alpha >= 1/6+o(1),
and AH forces equality in the limit. A strictly positive limsup
excess would disprove AH under RH. The strong pair-correlation
prediction F_T->1 uniformly on [1,2] gives 1/4 and D_T->1/12.
Positive limsup is only sufficient: D_T->0 need not imply AH.

## 3. First possible support beyond the known band

Fix 0<delta<1/2. Let g be even, smooth, nonnegative, supported
in (-delta/2,delta/2) with integral 1, and h its inverse Fourier
transform. Then the EXACT difference
  int g(v)[F_T(1-delta+v)-F_T(1+delta+v)]dv
is the M-normalized weighted pair sum with test
 h(u)[cos(2 pi(1-delta)u)-cos(2 pi(1+delta)u)].
It has zero diagonal and vanishes at all half-integers. By the
tail proof in section 2 this difference tends to zero under AH.
Under RH the lower band tends to 1-delta; under strong PCC the
upper band tends to 1 and the difference tends to -delta.
There is no use of uniformity as delta shrinks with T. For a
fixed delta the support can be arbitrarily close to 1 by
choosing that fixed delta small. Low-band correlation data alone
cannot distinguish the Lagarias-Rodgers compatible construction.

For comparison the Aquila preprint, Theorem 2, gives after
smoothing, provided 1+3delta/2<=1/(1-theta_i),
   upper band >= 1/2-delta+a_i(1+delta)-o(1).
It is short of the AH benchmark by 1/2-a_i(1+delta), not merely
a missing infinitesimal. Even the baseline 3/2-alpha over the
full [1,3/2] gives only 5/96 after integrating against 1-alpha/2.
The extra increments in that paper are tiny. Neither this nor
the nonnegative trace bound (2) proves a strict excess.

