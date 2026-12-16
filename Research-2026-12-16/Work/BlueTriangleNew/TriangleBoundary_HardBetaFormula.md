# An exact hard-cutoff Beta formula for the centered triangle under RH

The zero heights in the formula below are regularized, but the integer cutoff in the target is not. Fix an irrational θ in (0,1), write t=N+θ, and let K be an even nonnegative C∞ function supported in [-1,1] with integral one. Put K_H(u)=H K(Hu) and w(v)=∫K(u)e^(-ivu)du. Under ordinary RH, for H≥C_θ N,
\[
 \sum_{a,b\ge1,\ a+b\le N}(\Lambda(a)-1)(\Lambda(b)-1)
 =
 \sum_{\rho,\rho'} w(\gamma/H) w(\gamma'/H)
   \frac{\Gamma(\rho)\Gamma(\rho')}{\Gamma(\rho+\rho'+1)}
   t^{\rho+\rho'}+O_\theta(N).
\]
The double sum is absolutely convergent for each fixed H. This statement does **not** claim the comparable same-sign zero shells sum to O(N log² N).

## 1. Primitive of the full zero distribution and end control

Take U(x)=Σ_ρ x^ρ/ρ as a distribution on x>0 (the normalized primitive x^(-1/2)U(x) on log x has the zero Fourier series with coefficients 1/ρ, of polynomial growth). For x>1 the classical von Mangoldt explicit formula says, with half-weight at jumps if evaluating a point,
\[
 U(x)=x-\psi_0(x)-\log(2\pi)-\tfrac12\log(1-x^{-2}).
\]
Its canonical extension to x<1 from the Fourier series is determined by the zero symmetry:
\[
 U(x)=-xU(1/x)+x\sum_\rho\frac{(1/x)^\rho}{\rho(1-\rho)}.
\]
Indeed 1/(1-ρ)=-1/ρ+1/[ρ(1-ρ)], and the second sum is absolutely convergent, bounded by O(sqrt(x)) after multiplying by x. The RH prime number theorem then gives U(x)=O(sqrt(x)(1+log²x)) as x↓0. At x=1 the only unbounded term is logarithmic and locally integrable. There is no delta inserted by hand at 1: the derivative throughout is the distributional derivative of this locally integrable primitive. To check that the locally integrable representative agrees even across x=1 with the Fourier distribution, note that the even combination V(v)+V(-v), where V(v)=e^(-v/2)U(e^v), has absolutely convergent Fourier series with coefficients 1/[ρ(1-ρ)]. Any distribution supported only at v=0 left after matching the two sides would therefore be odd. The Fourier series for V itself is in H^{-ε}_loc for every ε>0: group zeros into unit bins, use the bound O(log(2+|j|)) on the number in bin j and |ρ|^(-1)=O((1+|j|)^(-1)); testing against a compact smooth cutoff reduces the Fourier transform bound to convolution of the ℓ² sequence O(log(2+|j|)/(1+|j|)) with a rapidly decaying kernel. In fact V is locally L². The candidate locally integrable representative is locally L² as well, so no nonzero distribution supported at a point remains.

Log smoothing gives
\[
 U_H(x)=\sum_\rho w(\gamma/H)x^\rho/\rho
       =\int K_H(u)e^{u/2}U(e^{-u}x)\,du .
\]
For x≤1/2 and H≥3, this yields uniformly |U_H(x)|≪sqrt(x)(1+log²x). On compact subintervals in x>0, U_H converges distributionally to U, and in C∞ on compact subsets away from the rational singular support (positive prime powers, their reciprocals, and 1). The latter assertion follows since the log convolution kernel has shrinking compact support. These estimates control the two x=0 endpoints in the paired integral: where x→0, integrate dU_H(x) by parts against the other factor, which is uniformly smooth near t; where x→t, use the same bound for U_H(t-x). On the remaining compact interval the singular supports of U(x) and U(t-x) are disjoint because their singular points are rational and t irrational. A smooth partition of unity therefore allows distributional convergence against a C∞-convergent factor. This proves convergence at the fixed hard t; pointwise interchange at coincident singularities would not suffice.

## 2. Exact identification with the Beta double sum

For fixed H, the smooth height weight makes Σ|w(γ/H)| and Σ|w(γ/H)/ρ| finite. Under RH the pointwise absolute series can be integrated on 0<x<t: its integrable majorant is proportional to x^(-1/2)(t-x)^(1/2). Thus the elementary Beta integral gives
\[
 \int_0^t U_H(t-x)\,dU_H(x)
 =\sum_{\rho,\rho'} w(\gamma/H)w(\gamma'/H)
       \frac{\Gamma(\rho)\Gamma(\rho')}{\Gamma(\rho+\rho'+1)}
       t^{\rho+\rho'}.
\]
This also proves absolute convergence of the sum without a separate gamma-tail argument. With μ=-dU on the positive half-line, the left side is the triangle total of μ_H⊗μ_H, where μ_H is the log-smoothed derivative. The signs cancel. Distributionally μ_H=∫K_H(u)e^{u/2}(D_u)_* μ du with D_u(x)=e^u x. The primitive-level formula and the disjoint-support argument above justify evaluation at t. Equivalently one may first test the convolution against a compact smooth function and only then take its primitive at the nonsingular t.

## 3. Compare to the actual integer weights at height H proportional to N

Write ν=dψ-1_{x≥1}dx and η=μ-ν, extending primitives by zero at x=0. For x>1 the primitive E of η is
\[
 E(x)=\log(2\pi)-1+\tfrac12\log(1-x^{-2}).
\]
For x<1 it is -U(x). Thus E is bounded on x≥2, is O(sqrt(x)(1+log²x)) near zero, and has only an integrable logarithmic singularity near 1. On x>2, η has an O(x^(-3)) density. In particular one may split η into a compact distribution supported in [0,3] and a finite smooth tail. The compact distribution is a derivative of a locally integrable function after the addition or subtraction of a compact smooth correction.

For |u|,|v|≤1/H and H≥C_θ N, terms ν×ν in the exact tilted triangle e^u a+e^v b≤t differ from the untilted value by O(N²/H). Integer atom pairs a+b≤N are unchanged, because their displacement is smaller than min(θ,1-θ)/2 for a,b≤2N, while larger coordinates cannot enter. For atom×Lebesgue, displaced interval length is O(N/H) per atom and ψ(2N)≪N. Lebesgue×Lebesgue follows by bounding the area of the displaced strip. The outer normalization e^((u+v)/2) changes this by another O(N²/H), since the absolute ν×ν mass in the relevant box is O(N²).

Mixed η×ν terms are uniformly O_θ(N): after integrating η first, the atom part samples E(e^(-u)(t-e^v n)) at arguments uniformly separated from 1 when the samples lie near 1. This follows from t=N+θ and the O(N/H) displacement estimate. The density part is O(N) since the only unbounded value is the integrable log at 1 under an affine change of variable. Negative arguments use the zero extension. Terms η×η are O(1) for N sufficiently large: the two compact parts lie entirely below the boundary, the smooth tails have bounded total variation, and in each compact×tail term the other primitive is smooth with uniformly bounded derivative on the compact support. All assertions are uniform in the stated u,v, making insertion of the compact log kernels legitimate; small N is absorbed.

Finally replacing ν by Σ_n (Λ(n)-1)δ_n adds the background measure ξ=1_{x≥1}dx-Σ_{n≥1}δ_n, whose primitive is bounded. A mixed triangular term with ξ is O(N) because the total variation of either other measure on [0,2N] is O(N). This proves the formula, and also shows that the fixed-N distributional H→∞ limit differs from the exact integer target by a definite O(N) correction.

## 4. Unresolved term

The formula removes the problem of justifying the hard endpoint for the two-zero transform; it is not a claim that the signed, comparable same-sign shell terms cancel. A separate argument controlling their aggregate is required. The classical weighted formula of Languasco and Zaccagnini concerns the Cesàro-weighted problem: https://arxiv.org/abs/1206.0251 . No passage to a hard endpoint is inferred from that weighted identity.

## 5. A signed estimate for far height-ratio blocks

Let A,B≥2 be dyadic heights, A≤B, for two positive zero height blocks. In the same-sign beta kernel absorb Γ(1/2+iγ)e^(πγ/2), the phase t^(iγ), and the analogous factors in γ' into the two vectors. These gamma factors have bounded absolute value (Stirling or the exact modulus identity on Re=1/2). Put v=γ+γ'. Its gamma denominator, with the now present compensating factor e^(-πv/2), equals a smooth symbol of order B^(-3/2) times exp(-iv log(v/B)), up to a separable linear phase and a constant. More explicitly one can localize v by a fixed smooth χ(v/B) equal to one on the possible sums, and write the resulting normalized kernel k_B as a symbol whose j-th derivative costs B^(-j), multiplied by that phase. The linear phase was absorbed into the two vectors. Then
\[
 \sup_{\xi\in\mathbb R}(1+\xi^2)|\widehat{k_B}(\xi)|\ll\sqrt B.
\]
For ξ in a bounded range this follows from the second derivative test, since the phase in v has curvature ≍1/B and the amplitude has bounded variation. Outside that range integration by parts after v=B y gives O_M(B^{1-M}(1+|ξ|)^(-M)) for any fixed M, with y in a fixed compact interval avoiding zero.

For zeros in one shell of size A and coefficients a_γ, Fourier inversion of (1+ξ²)^(-1) as a constant multiple of exp(-|γ-γ'|), together with the O(log(2A)) unit-interval zero density, gives
\[
\int_{\mathbb R}\frac{|\sum_\gamma a_\gamma e^{i\gamma\xi}|^2}{1+\xi^2}\,d\xi
 \ll \log(2A)\sum_\gamma|a_\gamma|^2.
\]
The same holds in the B shell. Cauchy–Schwarz in this weighted integral and the displayed Fourier bound for k_B control the signed block. The two coefficient norms are at most O(sqrt(A log(2A))) and O_M(sqrt(B log(2B))(1+B/H)^(-M)), respectively, since w is Schwartz. Including t B^(-3/2) therefore gives
\[
 \left|\mathrm{block}(A,B)\right|\ll_M
 t\sqrt{A/B}\log(2A)\log(2B)(1+B/H)^{-M}.
\]
The contribution of the union of entire rectangular dyadic blocks with A≤B/log²(2B), in both orders, is O(N log²(2N)) when H≍N. This follows by geometrically summing sqrt(A/B) over the smaller shells, leaving O(t log(2B)) per larger shell, and summing the larger shells with the Schwartz tail. It is not a bound for discarding a partially filled dyadic block without a separate argument. For opposite signs the gamma modulus is bounded by t times exp(-π min(|γ|,|γ'|))(1+||γ|-|γ'||)^(-3/2); absolute unit-density counting sums this to O(N).

The remaining comparable same-sign blocks are not estimated at the desired aggregate scale: summing the signed block bound directly only gives O(N log³(2N)). Closing that particular gap requires inter-block cancellation or a stronger true-zero estimate inside the weighted Parseval step.
