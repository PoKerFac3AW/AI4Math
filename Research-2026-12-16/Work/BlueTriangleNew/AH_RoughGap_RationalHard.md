# RationalAtom — a uniform upper bound on the exact microscopic gcd layers

Use AH_RoughGap_RationalGCD.md and its hypotheses, independent of strong AH.
Write Q[g,h] for the square with the two gcds **exactly** g,h. They are
coprime, g squarefree. The variable h may have high prime powers. For all
0≤η,η'≤θ, using the smooth tests of RationalAtom,

   Σ_{g≤T^η,h≤T^η'} |Q[g,h]| ≪ (η+1/L)(η'+1/L) (1+δ^−2) + o_δ(1).   (A)

Constants are uniform for all sufficiently small fixed δ in the displayed
main bound. In particular the full exact g=h=1 layer is O_δ(L^−2).
This result uses neither a spacing estimate for pD/N nor a Dirichlet GRH.
The price δ^−2 is real in this proof. Thus (A) by itself controls η,η'≪δ;
the preceding smooth large-layer result at fixed η,η' requires taking δ
small **after** fixing the mask. They cannot simply be combined to claim
that the entire squared norm vanishes.

## Exact local multipliers before Fourier integration

Choose H smooth compactly supported in (−1,θ₁), θ<θ₁<1/2, H=1 on [0,θ].
Insert H(u_N) and drop N<D, which the filters already force. Fourier expand
f'(u_D), H(u_N), D_δ(u_p+u_D−u_N−1) with phases +iξu_D, +iτu_N,
+iv(u_p+u_D−u_N−1) and conjugate with independent primed parameters.
Ignore scalar signs and retain 1/L on each side. The real prime factor is
P_G(t−v/L) times exp(−iv), and the rational side has local variables

   z=r^(−1/2−it) exp(i(ξ+v)u_r),    y=r^(−1/2+it) exp(i(τ−v)u_r).

Use the conjugates of primed variables on the second side. At prime r,
c_r=r/(r−1), the unrestricted reduced-rational Euler factor is

   J=1/(1−y)−c_r z,    A=−c_r z/J,    B_k=y^k/((1−y)J), k≥1.

In J, z occurs only to degree one, and never with y. A and B_k are the
relative local contributions of r|D and r^k|N, respectively. For r≥101
the two-sided correction for *exactly* the desired gcd valuations is

   K₀=1−A conjugate(A')−B₁ conjugate(B₁')         if r∤gh,
   K_D=A conjugate(A')                            if r|g,
   K_{N,k}=B_k conjugate(B_k')−B_{k+1} conjugate(B_{k+1}') if r^k∥h.

At primes r<101 impose exact constraints directly via the difference of
the two cumulative divisibility conditions (three terms for 0,0).
This costs only a bounded number of products, independent of valuations.

Use the product of these K over 101≤r≤T^θ₁, multiplying the pair of
unrestricted rational polynomials, each cut at D,N≤T^θ₁ with the small
prime constraints just described. This is exact **after Fourier inversion**.
Indeed the Taylor expansions converge absolutely on the stated polydisc:
c_r |z|(1+|y|)<1, so one may expand 1/J=(1−y)/(1−c_r z(1−y)).
Every new term increases, never decreases, the four integer labels by
integer multiples. Terms omitted from the unrestricted input by the upper
cutoffs could not contribute since f' and H vanish there. The local formal
power series identity then supplies the exact coefficients of the smaller
labels. There are only finitely many Euler factors for fixed T and their
absolute series majorants are independent of all Fourier parameters and
t. This explains why the support cutoff on the *input* is legitimate despite
the unrestricted local Euler identities. No reduction by a second gcd is
performed after expanding K.

## Size and summation

Let Δ₁=ξ−ξ'+v−v', Δ₂=τ−τ'−v+v'. Uniformly in all phases,

   K₀=1−r^−1(exp(iΔ₁u_r)+exp(iΔ₂u_r))+O(r^−3/2),
   |K_D| ≤ r^−1(1+C/√r),   |K_{N,k}| ≤ r^−k(1+C/√r).

K₀ is bounded away from zero for r≥101 (e.g. |J|≥1/(1+.1)−.102).
Hence inserting prescribed positive valuations in the product of all K₀
costs ≤ ∏_{r|gh,r≥101}(1+C'/√r)/(g_large h_large), where “large” here
retains only r≥101. In particular there is no constant >1 raised to
ω(gh) in the main term.

For |Δ_j|≤L^.5 the full product of K₀ is bounded in modulus by

    C (1+|Δ₁|)(1+|Δ₂|) / L².                                    (B)

Indeed its logarithmic modulus is −Σ_{j,r} cos(Δ_j u_r)/r+O(1).
Replacing 1/r by r^(−1−1/L), extending to all primes, and inserting the
higher powers costs O_{θ₁}(1) by Mertens and partial summation. The
result is −Σ_j log |ζ(1+(1−iΔ_j)/L)|+O(1); use the Laurent expansion.
For other phases the crude O(L²) bound suffices.

For the two unrestricted short rational polynomials, with the 1/L each,
Cauchy on the true height window costs O(1/(g_small h_small)), by rational
spacing ≫T^−2θ₁ and harmonic sums over multiples. Here “small” retains
r<101; the factor ∏_{r|g_small} c_r² is bounded by an absolute constant.
The off-diagonal errors are smaller than any assigned power by smoothness
and polynomial counts. The prime factors are uniformly bounded when
|v|,|v'|≤T^.05, otherwise a polynomial bound is enough. Taking (B) outside
the height means and integrating all six Fourier variables costs
O((1+δ^−2)/L²), since the v weights are δ times Schwartz functions of δv;
the complement of |Δ_j|≤L^.5 contributes O_{δ,J}(L^−J) for every J, and
the translation tails at T^.05 are negligible even after polynomial losses.
The bound obtained for each pair is therefore

   |Q[g,h]| ≪ [(1+δ^−2)/L² + O_{δ,J}(L^−J)] ×
                 ∏_{r|gh}(1+C'/√r)/(gh) + O_{δ,J}(T^−J).

Finally Σ_{n≤X} n^−1 ∏_{r|n}(1+C'/√r) ≪ 1+log X by expansion over
squarefree divisors, proving (A). This also works for fixed g,h and for
rectangles, including when just one coordinate is microscopic. For the
p≠p' near differences only, in (A) add O(δ)+o(1) for the common-p
diagonal (the original diagonal has g=D, h=N, so if η<min supp f the
extra term is actually zero); far pairs are negligible uniformly after
summing absolute values over the layers.

