# Single-center signed half-primitive: a sharp middle-range test

Paper proof under ordinary RH, using lane5/MellinPairs.md (R) and
its dyadic estimate (4). No PCC or GRH. This is not a proof of the
remaining signed bound. The test below is not obtained by imposing
positive energy estimates on both factors.

Write L=log N, H=exp(L^(2/3)), Y=N/L^2. Let J contain all positive
ordinates with multiplicity in dyadic shells [T,2T) with H<T<=Y.
Thus the final shell can extend beyond Y. Define the SINGLE polynomial

   q(x) = sum_(g in J) exp(i g log x)/sqrt(g),      x>0,
   p(u) = 2 Re[exp(-i pi/4) q(Nu)],                   0<u<1.

Put Rf(u)=f(1-u), p_+=(p+Rp)/2, p_-=(p-Rp)/2.
For the inclusive, ordered, Lambda-minus-one triangle S(N),

   S(N)/N = 2 Im int_0^1 q(Nu) q(N(1-u)) du + O(L^2)
          = ||p_+||_2^2 - ||p_-||_2^2 + O(L^2).                     (1)

Both equalities are pointwise, with no averaging in log N. In particular
the test is a difference of two NONNEGATIVE energies of the same real
function. It is necessary and sufficient to bound their difference by
O(L^2); neither energy individually has to be O(L^2). There is no
complex conjugation inside the first displayed integral.

## 1. Remove the sum cutoff without taking absolute values per zero

For T>=U let B(T,U) be the dyadic signed beta block in MellinPairs.
That note bounds it by sqrt(U/T) log(2T) log(2U), uniformly up to Y.
The same bound holds with cutoff identically 1: in its proof the auxiliary
eta(s/T) already makes the test compact. More precisely, replacing
chi(s/Y) by chi(s/Y)-1 gains (T/Y)^2 in the bound. Indeed the C^2 norm
of eta(v)[chi(Tv/Y)-1] on [1/2,5] is O((T/Y)^2) by evenness, Taylor,
and bounded chi''; the oscillatory transform proof there uses only these
two derivatives. Hence the cost of dropping chi on any selection of
whole dyadic rectangles with T<=Y is O(sum_T (T/Y)^2 log^2(2T))=O(L^2).
The restriction to comparable heights may be removed for the same
O(L^2) by summing sqrt(U/T) over U<=T/L^2. Terms T>H, U<=H cost
O(sum_(T>H) sqrt(H/T) log(2T) log(2H))=O(log^2(2H)).
Consequently (R) is twice the real part of the full positive square
J x J with the UNWEIGHTED beta kernel, plus O(L^2).

## 2. An exact half-integral followed by a harmless Stirling error

For any real g put c_g=Gamma(1/2+ig)/Gamma(1+ig). The Euler beta formula,
with real parts of both arguments 1, gives the identity

  int_0^1 c_g (Nu)^(ig) c_h (N(1-u))^(ih) du
    = N^(i(g+h)) Gamma(1/2+ig) Gamma(1/2+ih) / Gamma(2+i(g+h)).

At g>H, c_g=exp(-i pi/4)/sqrt(g)+O(g^(-3/2)); the summed uniform
error in a single polynomial is O(log(2H)/sqrt H) by unit zero counts.
On any unit interval of log x, q has squared L^2 norm O(L^3), uniformly
in the center. Indeed majorize by a smooth positive bump and bound the
kernel by C/(1+|g-h|^2). Use 2/sqrt(gh)<=1/g+1/h, unit counts
O(L) in this list and sum_(g in J) 1/g=O(L^2). Dividing (0,a) into
multiplicative subintervals gives, for every 0<a<=1,

  int_0^a |q(Nu)|^2 du << a L^3.                                       (2)

Thus in the integrated product replacing both c's costs o(1), via
Cauchy-Schwarz against (2). Since exp(-i pi/4)^2=-i, the sign in
(1) is PLUS the imaginary part. For the second equality, the mixed
opposite-sign terms in the expansion of p Rp are O(1): restore c_g,
c_(-h)=conj(c_h) as just justified, and apply the exponential opposite-
sign beta estimate of MellinPairs section 3. Finally
int p Rp = ||p_+||^2-||p_-||^2 by direct expansion. This step does not
invoke randomness or independence of the phases.

## 3. Exactly where one logarithm is lost; a weaker overlap test

Taking absolute values already at the level of the two energies above
replaces the difference by their sum ||p||^2. The same-sign integral
of q(Nu)^2 is not what controls ||p||^2: the positive term |q(Nu)|^2
survives. Bound (2) is O(L^3), not O(L^2). In its proof O(L^2) is just
the diagonal and the additional O(L) comes from the O(L) zero copies
inside a unit height neighborhood of each copy when one forgets phases.
This explains the loss without treating the genuine zeros as independent.

For any finite measurable partition P of [L^-2,1/2] let
    E(I)=int_I |q(Nu)|^2 du,  I*=1-I.
One sufficient condition for S(N)<<N L^2 is
    sum_(I in P) sqrt(E(I) E(I*)) << L^2.                            (3)
The omitted endpoints cost O(L^2) by (2) with a=L^-2 and Cauchy.
The rest follows by cellwise Cauchy and symmetry. The partition need
not be translation invariant; it may adapt to the true polynomial.
By (2), cells with min(E(I),E(I*))<=L^-2 max(E(I),E(I*)) need no work:
their combined cost is <=L^-1 sum_(I in P)(E(I)+E(I*)) << L^2.
More sharply when E(I)E(I*)>0, define
    r_I = Im int_I q(Nu) q(N(1-u)) du / sqrt(E(I) E(I*)).
Set r_I=0 for zero denominator. The cells with |r_I|<=L^-1 can
also be discarded at O(L^2) regardless of the sizes of their energies.
Thus the only remaining terms are the signed sum over simultaneously
energy-balanced AND phase-coherent mirrored cells, not the entire
square-sum. A sufficient version not requiring the individual r_I is
(3). These are genuine weakenings as functional criteria: for example a
function supported only in (0,1/2) has arbitrary energy and zero overlap,
and a real q has zero imaginary pairing regardless of overlap. The
examples concern general functions, not the actual zeta zero list.

A proof of (3) or of signed cancellation on the retained cells for the
real ordinates is NOT supplied by RH plus (2). In particular single
log-center signs, the exact frequency shell, and the factor N in both
phases must remain; changing one phase to its conjugate is invalid.

