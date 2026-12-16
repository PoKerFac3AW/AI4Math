# True prime reduction for the twisted double comb

Use AH_SpectralTwistedLambda and its .360<β<.364 template.
All conclusions concern that nonprincipal double comb, not the
remaining conductor sectors. Two statements have different hypotheses.

* **Unconditional:** replacing Λ(X),Λ(V) by prime-only θ(X),θ(V)
  changes the sum by O_δ(T^−.12). One can then discard the entire
  exact diagonal pX=V: no such pair exists.
* **Optional Dirichlet GRH:** the entire correlation is O(1) uniformly
  in 0<δ<.01, and the part on any prescribed character subfamily
  S_r has modulus ≪ Σ_r |S_r|/r² + o_δ(1). In particular every
  subfamily with |S_r|≪r^(1−η) is negligible. This does not give a
  saving on all characters. No spacing of Dirichlet zeros is assumed.

## 1. Hybrid bound from the interval large sieve

Group r≈P dyadically. For a family of polynomials define squared norm

   P^−2 Σ_{r≈P prime} Σ_{χ mod r,χ≠χ₀} ∫ |A_χ(t)|² |W_T(t)| dt/T,

using the same smooth height cutoff and Schwartz envelope as before.
For coefficients a_n on n≈D independent of r and χ, and j≥1 an
integer, the norm squared for Σ a_n χ(n)^j n^(ijt) is

   ≪ j [1+D/(TP²)+ P^−1(1+D/T)] Σ |a_n|².                         (1)

For j=1 the final P^−1 term may and will be removed. Conjugations and
signs are immaterial. To prove it, the nonprincipal j-th powers are
primitive and have at most j preimages each. For a time interval
|t|≤Y, Y≥T, rescale s=jt. To bound the s integral use Plancherel
on Σ a_n χ(n) 1_{|x−log n|≤1/(2jY)}. Its Fourier multiplier has
modulus ≫1/(jY) on |s|≤jY. At each x the inner integers lie in
an interval of length O(1+D/(jY)). The primitive interval large
sieve has cost ≪P²+1+D/(jY), by
[DeepMind PaperLib, largeSieve_Ioc_four_mul_le, lines 218–224](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean#L218-L224)
with Q=⌈2P⌉; its q/φ(q) weight is ≥1. Integration in x supplies
1/(jY), and dt=ds/j. The principal j-th powers have ≤j preimages
per r; ordinary Cauchy on the same interval instead costs
O(1+D/(jY)) for each of O(P) primes, units imposed on each sequence.
Normalize and sum the Schwartz tails Y=2^h T, giving (1).

Smooth masks involving β are legitimate here. Keep compact log
support constraints by restricting the original integers to their
possible dyadic blocks before Fourier separation. At fixed δ a
joint smooth Fourier expansion in β and log coordinates has bounded
absolute total weight. Each β factor is an exterior coefficient,
and each remaining sequence is independent of r. Dyadic counts and
all fixed divisor or log losses below are absorbed into T^ε.

## 2. Power saving before any zero hypothesis

Both full products have length ≤T^2.374; both have coefficient
squared sums ≪T^ε by the log weights, reciprocal factors and fixed
divisor bounds. For the left product combine pX before applying (1).
Since P≫T^.360, the j=1 bound gives norm ≪T^(.327+ε) for either
full or prime-only polynomial.

For X=b^j, j≥2, b prime, put b≈D. Then
T^2.20≤X≤T^2.374, so D≪T^1.187. On X≈H there are O(H^(1/j)) possibilities and
each squared coefficient is O(1/H); use that estimate uniformly.
The bracket in (1) is O(1), including the principal preimages.
Summing j≤O(log T) and bounding the short p factor pointwise by
O(T^.075), the left prime-power error norm is ≪T^(−.475+ε).
For V there is no short p and the same argument gives
≪T^(−.55+ε). Cauchy against the other full or prime-only side
now gives O_δ(T^−.12) including all dyadic costs. The proof applies
also after selecting any subsets S_r by positive majorization in
the squared norms. For prime X and V, pX is composite and cannot
equal V. The orthogonality relation on units therefore gives a
genuinely off-diagonal signed congruence statistic.

## 3. A conditional uniform bound, not a cancellation claim

Assume GRH for the primitive nonprincipal characters considered.
For any fixed smooth compact positive-frequency profile f supported
inside (0,3), put
   A_f(t)=Σ_n Λ(n) f(u_n) χ(n)n^(−1/2−it)/L.
On each block Y≤|t|≤2Y in the height range the normalized fourth
moment is O_f(1), uniformly in r,χ, also after translating the
interval by ≤T^.1. Here is an argument spelling out the zero input.

By the classical Weil explicit formula for a primitive character
(e.g. [the identity used in §4](https://arxiv.org/pdf/2610.41394#page=20);
use the exact conductor and gamma terms, not a fixed-q asymptotic),
A_f is bounded by O_f(1) plus a constant times
Σ_γ (1+|L(γ−t)|)^−4. Indeed the formula with inverse Fourier test
of f, scaled at L and translated by t, has no dual prime terms
because f is supported on positive frequencies. Conjugating the
character or reversing t gives either convention. The gamma term is
bounded by integrating a Schwartz weight against
[log r+log(2+|t+v/L|)]/L; there is no pole term. GRH ensures real
ordinates in this estimate, counted with multiplicity.

For each integer bin |L(γ−t)−h|≤1 choose a fixed nonnegative
Schwartz majorant k(v−h) of that bin with Fourier support in
[−.05,.05], obtained by squaring a low-band inverse transform
nonzero near zero and rescaling. The same formula bounds its zero
sum by O(1+log(2+|h|)/L) plus two short prime polynomials and
O(1) for the higher powers, since Σ_{p≤T^.05} log p/(pL)≪1.
The short prime fourth norms are O(1) uniformly in h: squaring
has length ≤T^.10, at most two orderings per product, coefficient
square sum ≪1 by the prime reciprocal sum with log weights, and
interval length ≫T^.8. Summing via Minkowski with weights
(1+|h|)^−4 yields the assertion without any zero-spacing hypothesis.
Prime-only versions follow also by the pointwise O(1) prime-power
bound for this normalization.

Separate each Dδ via its uniformly bounded Fourier L¹ norm.
Each frequency shifts the entire corresponding polynomial, including
the p factor on the left. Smooth profiles with β-dependent centres
are a uniformly bounded family. The high-frequency tails giving
shifts >T^.1 are negligible for fixed δ by the trivial polynomial
bound. Thus Hölder for the left product and the right factor, and
summation of the height weights, give O(1) per character before
the exterior coefficient. This proves the optional assertion.

