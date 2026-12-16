# A moving-prime divisor law in a single rational microbox

Use AH_SpectralMicrobox with smooth f,G, 1/2<x<1, η as there, and χ, Φ_T, E_w from UpperG. Assume ordinary RH and strong AH. For a statistic Z(D,N), denote by Y[Z] the **same** microbox Y with its actual reduced integer summands multiplied by Z. Define
    I(a)=∫ G(u) f(1−u+a) du,      I(0)=1.
Let B be any fixed smooth function compactly supported in (0,x−η). Then at every sufficiently small fixed δ>0, in the limit T→∞,

  E_w[χ Y[Σ_{ℓ|D prime} u_ℓ B(u_ℓ)] conjugate(Φ_T)] → ∫ B(a) da,      (1)
  E_w[χ Y[Σ_{ℓ|N prime} u_ℓ B(u_ℓ)] conjugate(Φ_T)] → ∫ B(a) I(a) da. (2)

Formula (2) allows any B compactly supported in (0,∞), and counts each distinct prime once. These are signed, complex first-moment identities, **not** probabilistic independence or a refutation. In particular if B is supported in (3η,x−η), D has full predicted density there even though I(a)=0 and N has none. These tests are on a single box, not on the gcd of two copies.

## 1. Independent local expansion before using a half-grid

Choose K supported in (1+x−η−κ,1+x+κ), equal to one on a neighbourhood of 2−supp G; choose 0<κ<η/2 sufficiently small that sup supp B<x−η−κ for (1). Require δ small enough for K to be one on the δ-enlargement of 2−supp G. For a smooth taper F and shift h put
  R(F,h)=Σ_{(D,N)=1} β_D(F) K(1+u_D−u_N+h) (D/N)^−it /√(DN),
  β_D(F)=−μ(D) D F′(u_D)/(Lφ(D)),   f_a(v)=f(v+a).
Use all positive D,N; at h=0 the K test enforces D>N. The relevant translates below are F=f_{j a}, h≤j a, j≥0. They have D≤T^(x+2η−j a) and N≤T^(3η+κ), by support. Hence the normalized L² norms, also with arbitrary subsets of the reduced pairs and fixed derivatives in the parameters, are bounded uniformly in the shifts on the compact ranges used, by separated rational frequencies with exponent ≤x+5η+κ<1 and the diagonal estimate of Microbox §1. In this argument derivatives are along the given translates, and no hard parameter-dependent subsets are differentiated.

Let A(F,h) and B_N(F,h) restrict R to ℓ|D and ℓ|N respectively for a prime ℓ, a=u_ℓ, z=ℓ^(−1/2−it), c=ℓ/(ℓ−1). Exactly
   A(F,h)=−c z (R−A−B_N)(F_a,h+a),
   B_N(F,h)=conj(z) (R−A)(F,h−a).
The first deletes both forbidden divisibilities because D is squarefree and the fraction reduced. The second permits more powers on N. Iterating to second order gives
   A(f,0)=−c z R(f_a,a) + c R(f_a,0)/ℓ − c² z² R(f_{2a},2a) + O_{L²}(ℓ^−3/2),
   B_N(f,0)=conj(z) R(f,−a) + c R(f_a,0)/ℓ + O_{L²}(ℓ^−3/2).
The remainders sum to o(1) on the prime support of B. We may put c=1 here at the same cost. In the first-moment calculation the z² term is negligible: after summing over primes use
  sup_{b in supp B} |Σ_{a≤b} u_ℓ B(a) ℓ^(−1−2it)|
only in the following weak sense. For every fixed b the normalized L² norm of this sum is power-small uniformly in b, by ordinary polynomial mean values at 2t, since ℓ≤T^(x−η) and u_ℓ is bounded below by a positive constant on supp B. Write R(f_{2a},2a) as a fixed endpoint plus the integral of its parameter derivative to obtain o(1) in L¹ by Cauchy and integration in b. No maximal inequality or pointwise supremum is required. This argument avoids a false reflection of a translated box whose centre may have crossed 1.

## 2. Paired evaluations

As in RationalAtom §1, insert the filter on χ R P_G at frequency 2 with multiplier D_δ. Its pairing with conjugate(Φ_T) differs by o(1) from the unfiltered pairing. Indeed for bounded h the shift by h/L of Φ_T is e^(−2ih)Φ_T+o_{L²}(1) by Microbox §1. This cancels the compensating exponential, and the height weight shifts negligibly. All marked R's have bounded normalized L² by §1 even before expansion: the number of prime divisors in the marked band is uniformly bounded by the positive lower support endpoint. The fixed smooth P_G is uniformly bounded by the explicit formula and separation. The Schwartz translation tails and χ Stirling error are handled as in Microbox §1, retaining the original rational sum. This produces exactly Y[Z]: the χ carrier contributes frequency one, and K is one on every retained summand. We may therefore evaluate the unfiltered pairing after the expansion.

To track the moving translations explicitly, the first-order z and conjugate(z) sums admit the UpperG reflection on their R factors whenever they are nonempty:
  χ R(F,h) = −Φ_T conjugate(Σ_n K(2−u_n+h) b̃_F(n) n^−s) + o_{L²}(1),
  b̃_F(n)=Σ_{d|n} μ(d) F(1−u_d),  s=1/2+it.
Here h=a in the first case, where the translated K support is strictly above 1 and the reflected n has u_n≤1−x+η+κ+a<1. For h=−a, only a≤3η+κ contributes by the original support, and the translated K can be kept below 2 since 10η<1−x. More precisely one may smoothly cut this N test outside a<4η, since N≤T^(3η+κ); this is harmless also for its second-order term, supported on a≤3η+κ. The h=0 second-order terms use the same reflection. These are applications of Microbox §1 to the translated K and f: its long-D argument needs the actual D,N separation above, not a blanket θ<1/2. The approximation and its first a derivative hold for every fixed a; the errors have bounded L² norm uniformly by the separated rational calculation and the short-side harmonic coefficient bound via Fourier inversion as in Gate §1. The direct contour formula for R is applied to F on the positive axis; f_a may be nonzero at zero, which is allowed in UpperG (7). If R vanishes because the translated support lies beyond the positive frequency range, take the same smooth extension, not a truncated derivative at 0.

Passing the reflection error through the ℓ sums does not require a rate. For z and conjugate(z) sums integrate the a derivative of the error as in §1; fixed partial prime sums now have bounded L² norm by their short length and Mertens. Cauchy with bounded P_G and dominated convergence in a give o(1). For the 1/ℓ terms use the bounded positive total harmonic weight and equicontinuity, or the same argument. These steps concern first moments only.

For the −z term the height match after reflection is n=pℓ. It is exact up to o(1): both sides have length below T^(1−c) for some fixed c>0 by the stated supports, so smooth height averaging suppresses unequal integers, even after polynomial label losses. Except p=ℓ,
   b̃_{f_a}(pℓ)=f(1−u_p)−f(1−u_p+a).
Indeed the two other terms are f(1+a) and −f(1), both zero. Also K(2−u_p−a+a)=1. Repeated p=ℓ has power-small total by the harmonic denominator p². The signs from the local expansion and the reflection cancel. By prime harmonic summation this gives ∫ B(a)(1−I(a)) da. For the conjugate(z) term the only match would be p=nℓ, impossible since the translated K keeps n>1. Here the single side p is short, sufficient to delete unequal terms.

Finally the two 1/ℓ corrections both match n=p and b̃_{f_a}(p)=−f(1−u_p+a), giving +∫ B(a)I(a) da. Adding proves (1)–(2). In particular the common 1/ℓ term is essential: treating a prime in D as freely insertable without the reduced denominator would miss exactly the amount in (2).

