# Short sign lobes disappear on the adaptive grid

Paper proof under RH. This joins AdaptiveSpectralPeak.md to ReflectionArea.md and PrimeOddResponse.md. The gain is local to fast sign reversals, **not** a bound for the remaining slow lobes.

Let N be a grid center (or any integer comparable to the box parameter X in AdaptiveSpectralPeak and in [X/2,5X/2]); λ=1+log N, T=exp((log N)^{2/3}). Use λ_X²≤R≤X/16 integral, λ_X=1+log X. Write z(n)=θ(n)−1 for n≥1, zero otherwise, with θ(n)=log n on primes and zero elsewhere. Define M_R by averaging translations through all integer offsets −R,…,R. Use the *same* smoothed sequence throughout:
    a(n) = [(M_R z)(n) − (M_R z)(N−n)]/2.
In particular this does not select new primes depending on a sign set.

Take dyadic R≤h<N/T. Use J_h from PrimeOddResponse (1), the single h term with its 1/h factor, formed at N, unaveraged. Interpolate J_h linearly between integers on the whole line. For
    r_h=max(R,⌊h/λ⌋)
delete all connected components of {J_h≠0} of length ≤ r_h, leaving V_h (zero also on the original zero set). In the notation of AdaptiveSpectralPeak, with its common Λ generating function,
    L_R(N) = (1/2) Σ_h Σ_{n∈ℤ} a(n) V_h(n) + O(Nλ²).                       (1)
All implied constants are uniform. Components may have nonintegral endpoints. No measure or spacing assumption on zeros is needed. More generally one can replace r_h by any integer in [R,h], at an extra error O(Nλ² Σ_h r_h/h); the displayed choice makes this sum bounded. Thus for the dyadic j→∞ test of that note one may even use r_h=max(R,⌊√j h/λ⌋) for its allowed j: the extra error is o(jNλ²). The residual target is still a signed bound; the test's little-o tolerance is used only for this optional enlargement.

## 1. Keeping a single center

AdaptiveSpectralPeak (1) replaces L_R by M_R tri at cost O(Nλ²). Replace Λ−1 by z in each triangle, uniformly at that cost by PrimeOddResponse §1. Use ReflectionArea §1 at each shifted center N+d with the same top dyadic H between N/4 and N/2 (the tent proof only needs H comparable to N). For X_i=Σ_{0≤k<h} z(i−k), the exact band is
    Δ_h(N+d)=Σ_i X_i[X_{N−1−i+d}−X_{N+2h−1−i+d}].
For all h≤H the box square sum on endpoints ≤4N is ≪Nhλ² by RH Selberg and Cramér as there, or ≪Nh(1+log(4N/h))². Thus the large h≥N/T contribute O(Nλ²) after normalization and dyadic summation. For h<R, averaging the bracket leaves at most 4h translations with weights 1/(2R+1), by interval cancellation. Cauchy thus charges O(Nλ² h/R) after division by h, summably. For R≤h<N/T we may replace d by 0 in the bracket at cost O(Nλ²√(R/h)) after division by h: each moved box differs by two boxes of length |d|, using zero extension at the low end. The sum of these costs is again O(Nλ²).

The remaining bands at N are exactly those treated algebraically in ReflectionArea §§2–3 and PrimeOddResponse §§2–3. Those calculations apply to any subset of dyadic h<N/T (their low cutoff is not needed). They give the pairing (1) with J_h in place of V_h and b(n)=[z(n)−z(N−n)]/2 on 1≤n<N, zero otherwise. We may instead use this same formula for b on all ℤ with z as defined above. Indeed J_h is supported within [−2h,N+2h]. On the exterior strips n≤0 and n≥N in this support, its supremum is O(√h), and its total variation there is O(√h): every involved G box in PrimeOddResponse (1) or its first difference formula is a low-end X with endpoint ≤5h or its reflection, of total square sum O(h²) by Cramér. Use Cauchy over the h offsets in J_h and over O(h) increments of the first difference. Summation by parts with RH prefix bound ≪√N λ² now charges O(√(Nh)λ²) per h, or O(Nλ²/√T) in total. This avoids a discontinuous cutoff for b at N.

## 2. A short-window dual bound

For any finitely supported sequence u on [−4h,N+4h], and 1≤s≤h integer, with ∂ denoting the forward unit difference,
    |Σ b(n)u(n)| ≪ √(Ns) λ (‖∂u‖₂ + ‖u‖₂/s).                           (2)
The same holds for a=M_R b by translation (and for supports enlarged by h). To see this, let S_t(n)=Σ_{k=0}^{t−1} b(n+k). On the required indices ‖S_t‖₂≪√(Nt) λ for 1≤t≤s by Selberg and Cramér for both reflected and direct boxes. In b(n)−S_s(n)/s average b(n)−b(n+t)=S_t(n)−S_t(n+1) over 0≤t<s. Transfer the difference to u and apply Cauchy; S_s/s gives the other term of (2). All indices in this argument are local to [−O(N),O(N)], without a positive-end truncation of z.

## 3. Second increments and smoothing of the sample

Write J=J_h and G=G_h. For integer 1≤t≤h,
    ‖G(·+t)−G‖₂ ≪ √(Nt) λ,       ‖∂J(·+t)−∂J‖₂ ≪ √(Nt) λ/h.             (3)
In the common box domain, use two length-t boxes for each X increment, plus the Lipschitz coefficient cost O((t/N)√(Nh)λ). The two strips lost by restriction to [h,N−1] have O(t) entries each, all low-end X or reflections; RH gives O(√h λ²) per entry, adequate since hλ²≪N. The second bound follows from
    h∂J(n)=G(n+2h)−G(n+h)−G(n)+G(n−h).
Consequently u=J−M_R J satisfies
    ‖∂u‖₂ ≪ √(NR)λ/h,         ‖u‖₂ ≪ R√(NR)λ/h.
For the second estimate group offsets t,−t and telescope the centered second difference into t translated differences of ∂J at separation t. Applying (2) with s=R and using symmetry of the averaging operator replaces b by a against the full J at cost O(Nλ² R/h) per scale. This is done **before** the sign deletion; the clipped function need not satisfy (3).

## 4. Arbitrary short lobes

Let F be the continuous linear interpolant of J, D its piecewise constant derivative, and W the union of the deleted components. For all real |t|≤h,
    ∫ |D(x+t)−D(x)|² dx ≪ N |t| λ²/h².                                  (4)
Indeed for t≥0 the left side is the linear interpolation of the squared discrete norms in (3) at ⌊t⌋ and ⌈t⌉, with zero norm at 0. Negative shifts give the same bound.

For each component I of W, ∫_I D=0 since both endpoint values vanish. Group lengths in (l/2,l] with l=r_h, r_h/2, …, down to arbitrarily short lengths. For each group,
    Σ_I ∫_I |D|² = Σ_I (2|I|)^{−1} ∫_I∫_I |D(x)−D(y)|² dx dy
      ≤ l^{−1} ∫_{−l}^l ∫_ℝ |D(x+t)−D(x)|² dx dt ≪ N l λ²/h².
Disjointness of components is all that is used. Sum geometrically to get ‖1_W D‖₂≪√(N r_h)λ/h. The function F 1_W is continuous with derivative 1_W D almost everywhere (there are finitely many affine pieces, even with whole intervals of zeros). Its continuous L² norm is ≤r_h ‖1_W D‖₂ by integrating from each left zero. For the integer samples u=J−V_h, Cauchy over each unit interval gives ‖∂u‖₂≤‖1_W D‖₂ and ‖u‖₂≤√2(‖F 1_W‖₂+‖1_W D‖₂), the latter from comparing the left sample with every value on that interval. Apply (2) to a with s=r_h. The cost is O(Nλ² r_h/h) as claimed. All deleted lobes can be charged simultaneously. Reflection sends lobes to lobes of the same length, so V_h remains odd about N/2.

The long sign components are not known to have small total paired mass. In particular a depends on the same primes used to form V_h, and neither odd symmetry nor a positive moment estimate alone bounds (1) at the desired order.