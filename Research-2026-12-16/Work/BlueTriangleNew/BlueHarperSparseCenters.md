# Sparsity of simultaneous quartic mirror obstructions in the physical center

Paper corollary under ordinary RH of BlueHarperQuarticSignal (BQS)
and VaughanHarperGram. This concerns the actual sharp field. It does
not prove the pointwise bound for an arbitrary prescribed center.

Fix large T and let X run over integers with T<=X<=T^(1/.86).
Use L=log T in this note, J=log L and h=K L^(-1/4), K>0 fixed.
Use the definitions of BQS with this common h, c=2/7-4h.
Its uniformity is unchanged since log(2X) is comparable to L.
Write ||.|| for the same smooth frequency norm majorizing m~T;
the physical cutoff a_X, rational cutoff, b_q, and actual
alpha=m/X are evaluated at X. The signed middle shell need
only be considered when it is nonempty.

For ANY list of centers X_j with log X_j spaced at least 1 apart,
and a FIXED interval I in [2,T^(4/7+h)], one has
 sum_j ||P22(I;X_j)||^2/X_j <<_K L (1+L h^3).                     (1)
For intervals chosen independently at the centers one has
 sum_j sup_I ||P22(I;X_j)||^2/X_j <<_K J^2 L (1+L h^3).           (2)
The supremum is outside the m integral. Consequently outside
O_K(J^2 L^(1/4)) unit log-X bands, the actual unprojected
positive norm bound O_K(X L) holds for EVERY such interval
and EVERY admissible center in the band. For one fixed interval
the number of exceptional bands is O_K(L^(1/4)). This follows
from (2), (1), and BQS by choosing one violating integer per
exceptional band and splitting the bands by parity.

## 1. A common Mellin polynomial

For any arithmetic submask A in the BQS family (1), common to
all X_j, write
  C_A(s)=sum_{q in A} mu(q)/phi(q) prod_{p|q}(p^(1-s)-1),
  J_A=sum_{q in A} 1/phi(q).
For the full family J_A << (1+h L) h^2 by the two doubled-range
prime harmonic bounds (split each exponent interval over width
O(h) into doubled intervals and use Chebyshev), followed by the
reciprocal-phi sum up to T^(9h). Every q here is squarefree,
distinct and >1. The RH replacement of b_q in VHW and SCS has
power-saving squared error after normalization by X, uniformly
in A and X. Indeed q<=T^.58 and X>=T. The original rational
cutoff and the physical smooth interpolation have the same
negligible errors as in VHW. There are O(L) sample centers.
It thus suffices to estimate the physical field with the fixed
C_A, which has no pole contribution at s=1.

Partition the smooth physical profile in u=n/X into doubled
blocks u~r, r=2^(-k), c1 L^-2<=r<=4, by a fixed smooth partition.
Each resulting amplitude a_{X,r}(u) is bounded, with a fixed
number of derivatives costing fixed powers of L after rescaling.
As in VHW, shift Mellin inversion to 1/2 and truncate to
  c2 T r <= |t| <= C2 T r.
The band is the SAME for every center, since the phase is
t log u - 2 pi m u (up to sign convention) and m~T. Off it
integration by parts in log u gives arbitrary power saving:
the phase derivative is bounded below by a constant times
|t|+Tr and all higher derivatives cost O(Tr). The polynomial
and zeta have only fixed polynomial growth there. The prescribed
number of integrations is fixed in advance.

Put F_r(y)=(2 pi)^(-1) int_band zeta(s) C_A(s) exp(i t y) dt,
s=1/2+it. After normalization by sqrt X the contribution is
       int_0^infty a_{X,r}(u) u^(-1/2) F_r(log(X u)) e(-m u) du.
Plancherel in m bounds its squared norm by
   O(1/T) int_{u~r} |F_r(log(Xu))|^2 du/u.
At fixed r the intervals log(X_j u) have bounded overlap,
irrespective of the cutoff shapes. Thus Plancherel in y and
VaughanHarperGram at height Tr give a total <= C r L J_A,
since C_A has length <=T^.58 and exact squared Gram norm J_A.
Sum in square root using sum_r sqrt(r)<<1. We have proved
      sum_j ||P_A(X_j)||^2/X_j << L J_A + O(T^-c3),               (3)
for an absolute c3>0. This proves (1) and avoids any loss from
the widening end taper.

## 2. Moving sharp endpoints

Partition [2,T^theta] on the log-q axis into cells of width
at most L^-4 with O(L^5) cells, theta=4/7+h. For the two cells
cut by endpoints use VHW directly even if the included subsets
vary arbitrarily with j. Their J_A at each center is
O(J (L^-4+T^(-.5))) by the elementary q/phi(q)<<J and the
minimum q>T^.5. The sum of these errors in squared norm over
all sample points is negligible relative to L.

For the complete cells use the ordinary binary interval tree.
At most two nodes per depth represent each chosen interval.
Cauchy costs O(J), then sum at each depth over ALL disjoint
nodes in (3), whose J_A sum to at most that of the full family.
There are O(J) depths and the number of power tails is polynomial
in L. This proves (2). No assertion of angular independence or
uniform pointwise cancellation is used.

