# Removing a large spurious peak at one and the same hard parameter

Paper result under ordinary RH. This is not the selection by total
sign in VaughanSignedTuning. Here the endpoint artifact is cancelled
SEPARATELY, and one controls the remaining mixed errors at that same
point. A true residual signed square is identified, not bounded.

Let H=K^h, M=K/H, L=log K, with h in a compact subinterval of (2/3,3/4).
Fix a>0 with 20a<min(1-h,3h-2,3-4h). Use a unit grid of
s in [aL,2aL], U=U1=exp(s), U0=K^(a/2), J=L^(1/3),
V=H exp(J)/U, V'=V exp(tau), -1<=tau<=0. Use the same b, phi,
D_b as VaughanSignedTuning. Let I_c,T_c denote the centered hard
choice, I_h,T_h the ordinary hard choice as in VaughanHardPeak.
For some single pair (s,tau), with a fixed c>0,
  |B(T_h,T_h)-B(T_c,T_c)| + |B(f,I_h)-B(f,I_c)|
                        + |B(I_h,I_h)-B(I_c,I_c)| << K^(1-c),          (1)
  |B(f,I_c)|+|B(I_c,I_c)| << K L.                                      (2)
In particular B(T_h,T_h) differs from B(f,f) by O(K L) without
cancelling a huge mixed term against a huge first square. Yet
 E(T_h) asymp K V J/(M^2 L^2)
is larger than K by a fixed power. It is the sign, not the norm,
that removes this artificial feature.

## 1. Uniform jump expansion to adequate precision

Set Z=K/V'=M U exp(-J-tau). Write shell transforms as vectors with
norm ||.||=sqrt(E(.)), using the same B for the shell bilinear map
on vectors. Put
 P(m)=sum_{j=1,2} (-1)^(j-1) K/(2 pi i m)^j
                sum_{x=k/l} F_l Bhat_j(Zx-m),
 B_j(u)=b^(j-1)(u)/u.
Here b^(j-1) denotes the derivative of order j-1, not a power.
The fractions are reduced, 1<=l<=U, c1 exp(J)/U<=|x|<=C1 exp(J)/U
with fixed sufficiently wide margins. The signed jump calculation of
VaughanHardPeak, integrating by parts THREE times, gives
 S(T_h)=S(T_c)+P+R,   S(I_h)=S(I_c)-P-R,
 ||R|| << K^epsilon(K/V+K/M^3),   ||P|| << K^(1+epsilon)/(M^(3/2)sqrt U).
Indeed the spacing is >=Z/U^2>=M exp(-J)/U. The j=2 term on its own
has the same norm bound divided by M. The tails from other fractions
are rapidly small. The last norm bound uses sum l |F_l|^2 <<1/L and
exp(J)=K^o(1). Uniformly ||I_c||+||T_c||<<sqrt K L^2 by the truncation
argument in VaughanSignedTuning section 1 with the current parameters:
U exp(J)<<sqrt M, V>M^2 by a fixed power, and U/M saves a power.
Thus every product involving R costs O(K^(1-c)): after division by
K the two largest cross terms with P cost at most
 K^(O(epsilon)) (sqrt(U/M)+ K/M^(9/2)).
The other products with R are smaller within the stated margins.
The energy assertion follows from VaughanHardPeak and the reverse
triangle inequality, uniformly since the centered norm is now uniform.

## 2. A true zero of B(P,P) in every short cell

Partition [-1,0] into equal cells of length W comparable to K^(4a)/M.
In each cell B(P,P) is continuous and real. We show it takes both
signs there. Put g(v)=phi(v)/v^2 and A0=K^2/(M^3 U^2 L^2).
As in section 3 of VaughanSignedTuning,
 B(P,P)= -D_b K^2/(4 pi^2 M^3) sum_{x=k/l} F_l^2 g(Zx/M)e(-Zx)
           +o(A0).
The j=2 product corrections and smooth replacement errors cost
O(K^(2+O(epsilon))/(M^4 U)), which is o(A0). Choose a fixed
v0>0 with g(v0) nonzero, a prime .6U<l0<.8U, and k0 the nearest
integer to v0 exp(tau0+J) l0/U at the cell midpoint tau0.
Then x0=k0/l0 is reduced, positive, and Zx0/M=v0+o(1) throughout
the cell. Also |F_{l0}|>>1/(U L).
Use the two positive tests of VaughanSignedTuning, each with a smooth
bump of integral one rescaled inside this cell. After rescaling,
all nonresonant derivatives of the PHASE at first order are at least
a constant times W M exp(-J)/U >= K^(2a-o(1)), and the corresponding
higher derivatives are bounded by constants times the first. The
smooth amplitudes have bounded rescaled derivatives. Integration by
parts therefore removes all other phases at arbitrary power precision.
The x0,-x0 pair gives opposite signs of size >> A0 in the two tested
integrals. This proves a zero inside every cell without using f or
I_c and without any approximation of its location in the next steps.

## 3. Transport of the centered remainder on the same cells

For each s, define osc_I(tau) to be the largest norm difference of
S(I_c) at any two points of the cell containing tau. Uniformly in s,
  ||osc_I||_{L2(tau)} << sqrt(K W) L^2 + K^epsilon K/V.                (3)
For the smooth part the tau derivative has norm O(sqrt K L) by
VaughanSupercriticalMixed with a differentiated cutoff, so its
contribution is even O(W sqrt K L). For the edge, use the uniform
Fourier truncation up to K^100 of VaughanSignedTuning section 1.
The total quadrature and truncation error is O(K^epsilon K/V).
For each doubled Mellin band |u|~D>=1, the Hilbert-valued function
G_D of tau has L2 norm O(sqrt K L/sqrt D) and derivative L2 norm
O(sqrt K L sqrt D), by Plancherel and the pole-subtracted, pointwise
in u bound there. The lowest band uses D=1.
For DW<=1 the oscillation L2 norm is bounded by W ||G_D'||_2.
For DW>1 use
 sum_cells W sup_cell ||G_D||^2
    <= ||G_D||_2^2 + 2W ||G_D||_2 ||G_D'||_2
by integrating the derivative of the squared norm within each cell.
Either way the oscillation costs O(sqrt(K W)L), and there are O(L)
bands. This proves (3), including arbitrary near-jump points.

## 4. Mixed products of the moving jump

For any fixed shell vector G one has
  ||B(P,G)||_{L2(tau)} << K^(1+epsilon) M^(-2) ||G||.                   (4)
Indeed for each retained x the function of alpha=Zx obtained by
convolving phi(m/M)e(-m)(M/m)^j G(m) with Bhat_j(alpha-m) has
Lebesgue L2 norm O(sqrt M ||G||) by Young's inequality. On the
retained range |d alpha/d tau| comparable to M, its L2(tau) norm
is O(||G||). Restore K/M^(j+1) and use
 sum_{x=k/l} |F_l| << K^epsilon
from O(l exp(J)/U) admissible numerators and |F_l|<<1/(phi(l)L).
The same estimate for the tau derivative costs an extra M by
differentiating the translated Schwartz function.

We may use (4) for the CELL SUPREMUM of B(P,G), at cost an extra
O(sqrt(1+MW)) by the preceding squared-norm inequality.
For moving G=S(I_c) the same cell supremum estimate with ||G||
replaced by O(sqrt K L^2) holds up to an additive
 O(K^epsilon K/V sup_tau ||P||).
To verify this, for the edge write the truncated Fourier integral of
section 3. Each vector coefficient is independent of tau and its
scalar phase exp(i u tau) has modulus one. Take the supremum before
applying the integral triangle inequality, then Minkowski over cells.
The integrated coefficient norms cost O(sqrt K L^2). For the smooth
part use the vector at -1 plus the integral of its derivative up to
tau; the same triangle inequality applies to each fixed derivative
vector. The remaining uniform truncation error gives the stated
additive term. For G=S(f) simply use (4).
Consequently in either case
 (sum_cells W sup_cell |B(P,G)|^2)^(1/2) << K^(1-c),
since K^(1/2+epsilon) M^(-2) K^(2a) saves a fixed power by
20a<3-4h. The additive error was checked in section 1.

## 5. One simultaneous choice

By VaughanCenteredHard the grid-times-tau average of |B(f,I_c)|
is O(K L), while the average of ||I_c||^2 is O(K(1+J)^2)=O(K L).
Thus with a sufficiently large constant a set of normalized measure
at least 3/4 satisfies both bounds. By (3), outside a set of vanishing
measure the oscillation of I_c on the entire associated cell is
O(K^(1/2-c)) for a smaller fixed c>0. By section 4 both jump cross
products on the full cell are O(K^(1-c)) with the same exception
convention, shrinking c again. These events must intersect at some
s and cell. By Cauchy and (3), the two centered bounds at a good
point persist throughout that cell. Retain this s and take the zero
of B(P,P) guaranteed by section 2 IN THIS CELL. The exact expansions
of section 1 and the two small jump cross products give (1),(2).

This does not estimate the genuine B(T_c,T_c). It proves that
a large artificial peak can be removed at a common hard parameter
without needing a second, unrelated choice for the mixed terms.
No analytic estimates here are formalized in Lean.
