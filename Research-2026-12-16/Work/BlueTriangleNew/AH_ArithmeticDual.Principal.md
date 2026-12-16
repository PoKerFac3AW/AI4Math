# Arithmetic dual VIII — the full principal unit-group projection is O(δ)

Paper proof for the actual smooth averaged Vaughan bΛ × bΛ expansion, with exactly the extension in AH_ArithmeticDual.FullEquality, and the progression in AH_ArithmeticDual.LowConductors. No RH, AH, GRH or prime-pair conjecture. We use L=log T, u_d=log d/L. All limits T→∞ precede δ↓0. Fixed masks may depend smoothly on the original log coordinates but not on δ, aside from the two original Dδ factors. No extra hard cut on g, h, v, or the four-frequency integers is made.

**Result.** In the reciprocal phase e(−hv N⁻¹/M), take its projection to the principal character of the unit group modulo M, keeping the complete (h,v) lattice. The contribution Pδ(T) satisfies

    limsup_T |Pδ(T)| ≪ δ.                                             (1)

This does not assert pointwise smallness at a fixed modulus. It includes both complete axes and their overlap automatically. The nonprincipal sectors are not part of (1).

## 1. Exact sublattices and their signs

Write A=pac, B=ra'c', g=(lA,kB), N=lA/g, M=kB/g. To avoid confusion with a,c above denote the splitting labels by J,R,S,E. Use positive t, e(u)=exp(2πiu), and k,l>0 from e(kx−lx'). Negative t reverses the phase signs. With P(y,y') the first two transformed integrals, define

    ψ(h,v)=M⁻¹∫P(y,(Ny+h)/M)e(−vy/M)dy.

The principal projection replaces the phase by c_M(hv)/φ(M), where c_M is the Ramanujan sum. Exactly,

    Pδ sector at fixed outer labels =
      Σ_{JRSE=M} μ(J)μ(E) RSE/φ(M) · Σ_{b,d∈ℤ} ψ(RE b,SE d).           (2)

Indeed c_M(hv)=Σ_{D|M,D|hv}D μ(M/D). Set R=(|h|,D), then h=R x, (x,D/R)=1, v=(D/R)d; inclusion-exclusion over E|D/R gives x=Eb and D/R=SE. This works also for h=0: the coprimality indicator retains only D/R=1, by cancellation. In particular no axis is thrown away in (2).

By two ordinary Poisson identities on these sublattices the inner sum equals

    (J/E) Σ_{n,m∈ℤ} e(JNmn/E) ∫ P(JR n,y') e(−JS m y') dy'.         (3)

First sum d to put y=M n/(SE)=JR n, then sum b on the progression y'=(Ny+RE b)/M. Its spacing is RE/M=1/(JS), and its shift produces the displayed positive phase. The Jacobian is M/(RSE²)=J/E. Compact smooth extensions and Schwartz Fourier decay justify these identities at each fixed height block. Here n,m are new dual labels, not the four-frequency integers of Near.

## 2. Critical point, amplitude and uniform error

Use the common smooth height cut T^.8≲t≲T^1.01 and the two first stationary cutoffs of LowConductors. Original height tails were removed **before** the character projection; (1) concerns precisely this retained representation. At the level of (3) the positive real y forces n≥1. Only m≥1 and JS m y' comparable to t can have a stationary point. With t≈τ and y'≈Y', away from this condition repeated integration in y'/Y' saves arbitrary powers of (τ+JS|m|Y')^−1. The variable y' is at least a constant times T^−.01 on the common extension. Thus even after summing signed m the loss is only a fixed power; all other labels are polynomially bounded. The smooth transition near the stationary point can be chosen to equal one on a neighborhood of it.

For fixed positive labels put

    t₀=2π JNmn/E,  λ=log(t₀/(2π))/L.
    x₀=t₀/(2πk),  x'₀=t₀/(2πl),  y=JR n,  y'₀=t₀/(2π JS m)=N n/(SE).

At these points Ay x₀=By'₀ x'₀. The three spatial phases have signs +,−,− and total signature −1. Their stationary residual, before e(JNmn/E), is t(log(t/t₀)−1); indeed the linear terms give −t, and the logarithmic ratio is t/t₀. The stationary second derivative in t is 1/t₀. The resulting +1 signature cancels the other signature, and exp(−it₀)e(JNmn/E)=1. The complete amplitude calculation, excluding the Ramanujan coefficient and the original smooth normalized log weights, is

    (J/E) · [AB·JR n·kl·JS m]^−1/2 · √(2π t₀)/T
       = 2π/(TgRSE²) = (t₀/T)/(gMN mn).                            (4)

In particular the J/E is not to be inserted a second time. The residual weight is W(t₀/T) times the original normalized smooth masks evaluated at the four coordinates above, including both Dδ factors. The sign reversal for negative heights gives the same evaluation with W(−t₀/T).

Here are error details. On dyadic pieces τ,X,X',Y' use z coordinates 2πkx/t,2πlx'/t,2πJS m y'/t. On compact critical ranges each of the three phases ±(z−1−log z) is a signed quadratic after the smooth square-root change as in Euler §2. For t₀ comparable to τ, the t phase, after removing its value at t₀, is t₀[(t/t₀)log(t/t₀)−t/t₀+1]; the same smooth quadratic change applies. The spatial quadratic coordinates can further be multiplied by √(t/t₀), giving a fixed nonsingular quadratic in four variables with parameter t₀. Fourier inversion of the compact amplitude against that quadratic gives the evaluation above with absolute remainder bounded by O_δ(τ^−1) times the positive scale in (4), times bounded height weights. This holds even if the critical point lies outside the support: use smooth zero extension, not a hard inclusion of the saddle. Away from the chart use repeated integration by parts in a noncritical coordinate. When t₀ is outside a sufficiently large fixed multiple of the τ block, the derivative log(t/t₀) is bounded away from zero after the spatial quadratic change; equivalently integrate in t at fixed rescaled spatial quadratic coordinates. Arbitrarily high inverse powers of τ suffice for these pieces. The first two stationary cutoffs evaluate to one at their critical points.

The total absolute size at the scale 1/(gMN mn) with the Ramanujan coefficients and polynomial label ranges costs at most L^C. Indeed gMN=lA·kB/g, RSE/φ(M)≤d₂(M), the number of splittings is ≤d₄(M), and the two outer products gN,gM have at most d₄(gN)d₄(gM) factorizations. Sum over g,M,N,m,n with reciprocal weights, using fixed divisor moments as in LowConductors §3. The bounded-overlap smooth dyadic decompositions also cost at most log powers. Thus all stationary remainders together are o(1). This justifies using (4) for the projected sum without estimating the much longer unsigned original lattice by a stationary error.

## 3. Two independent Mellin variables

Attach a smooth compact cutoff in the six nonnegative outer log variables
    X=(u_a,u_c,u_l),   Y=(u_{a'},u_{c'},u_k)
equal to one throughout the contributing range, which is bounded by the original masks and height cutoff. The short prime coordinates are α=u_p and β=u_r in the two original separated bands. Let

    s=u_A+u_y+λ−u_k−2,        λ=log(JNmn/E)/L.

Both D arguments are s. The four stationary log coordinates become

    λ−u_k,   2+s−λ+u_k−u_A,   λ−u_l,   2+s−λ+u_l−u_B

in x,y,x',y' order. Denote by G(X,Y;α,β,s,λ) the compact smooth factor with Dδ(s)² and the height weight removed. It has uniformly bounded derivatives in X,Y, independent of δ. Inverting these formulas gives

    m=(REg/(kl)) T^(2λ−2−s),       n=(SEg/(AB)) T^(2+s−λ).

Indeed n=y/(JR) and m=T^λ E/(JNn). The absolute Jacobian from ds dλ to dm/m dn/n is L².

For each outer tuple apply Mellin inversion to the m,n test, with inverse powers m^−z n^−w, on
    z=(c₀+iU)/L,    w=(c₀+iV)/L,   c₀=1/10.
The positive powers in the transform are therefore

    (REg/(kl))^z (SEg/(AB))^w · T^((2λ−2−s)z+(2+s−λ)w).             (5)

The factor L² in the Jacobian cancels dz dw normalized as dU dV/L². The two harmonic sums over positive m,n give ζ(1+z)ζ(1+w), **both on absolutely convergent lines**. No contour crossing or residue removal occurs. The remaining real integrations carry measure ds dλ, weight Dδ(s)² and the smooth height factor (t₀/T)W(t₀/T) with the same height cutoff, now t₀=2πT^λ. Its L¹(dλ) norm is O(1/L). Using Dδ on a support of length O(δ) gives δ/L before frequency estimates.

Fourier invert G after multiplication by exp(ΣX+ΣY), with six shifted parameters (1+iξ_i)/L on the outer integers, so the original test uses their negative powers. At fixed T (and fixed δ) the shifted products are absolutely convergent; the real parts of all first-order Euler denominators are strictly greater than 1. The integrations can first be truncated or justified by Fourier decay in ξ, U−V and (2U−V)/L, detailed below.
## 4. The signed local table

At generic prime ℓ the denominator gMN charges ℓ to the maximum of the two outer valuations. The factor RSE/φ(M) is (M/φ(M))/J. Except for ℓ|J, the first correction M/φ(M) is 1+O(1/ℓ); ℓ|J has an extra 1/ℓ and is second order. A valuation one in N alone, M alone, or simultaneously on the two outer sides (hence in g) gives the complete first-order table below. The displayed exponents are the **positive powers of ℓ** from the first part of (5), in addition to the negative outer shifts. A signed multiplicity b thus yields ζ(1+outer shifts−displayed exponent)^b, kept separately for each label. The signs on both triples are (−1,−1,+1).

    source                                exponent   signed multiplicity
    N only: a,c                             −w            −2
    N only: l                               −z            +1
    M only, assigned R: a',c'               z−w           −2
    M only, assigned R: k                    0            +1
    M only, assigned S: a',c'                0            −2
    M only, assigned S: k                    w−z           +1
    M only, assigned E: a',c'                z            +2
    M only, assigned E: k                    w            −1
    g: a,c paired with a',c'                z−w           +4
    g: a,c with k or l with a',c'            0            −4
    g: l with k                             w−z           +1

The reversed signs on E come from μ(E). Thus grouped **for size only** the exponents at 0, ±(z−w), ±z, ±w are −5,+4,+3,−3. All residual prime products are uniformly bounded: total outer degree costs at least its degree in real shifts divided by L, while the positive powers in (5) consume at most 2c₀ times that degree divided by L. Higher valuation contributions are bounded by a convergent sum of polynomial multiplicities times ℓ^−j from maximum valuation j≥2. At the forced p,r the maximum valuation is at least one, giving O(1/(pr)) together, even when the short prime also occurs in other labels. Their real numerator shifts contribute at most exp(O((log p+log r)/L))=O(1). Local extraction corrections at those primes are bounded. No uniform lower bound on a residual Euler product is needed.

## 5. Integrating all the frequencies

Write ⟨u⟩=1+|u| and D₀=U−V. For |ξ|≤√L and |U|+|V|≤cL with c sufficiently small, Laurent expansion around 1 and the positive real shifts show that the outer product is bounded by

    C (1+|ξ|)^C/(pr L) · ⟨D₀⟩^−4 ⟨V⟩³/⟨U⟩³.                       (6)

Each fixed real shift plus its imaginary argument has magnitude comparable, up to (1+|ξ|)^±C, to the corresponding bracket divided by L. This is why signed multiplicities can be combined for estimates, although the exact ζ factors differ. The extra ζ(1+z)ζ(1+w) cost at most C L²/(⟨U⟩⟨V⟩). After multiplying δ/L from §3, the absolute envelope up to integrable ξ factors and 1/(pr) is

    C δ ⟨U−V⟩^−4 ⟨V⟩²/⟨U⟩⁴.                                      (7)

It is integrable on ℝ²: ⟨V⟩²≤⟨U⟩²⟨U−V⟩².

For completeness the same envelope works globally with a polynomial loss (1+(|U|+|V|)/L)^C. For ζ(1+s) with 0<Re s≤1 and |Im s| bounded below by a fixed positive number, both ζ and its reciprocal are at most polynomial in 1+|Im s|, uniformly down to the line. One elementary justification: Euler summation continuation and its derivative give O_c(1+|t|) for ζ and ζ' on this region, |t|≥c. The nonnegative trigonometric polynomial 3+4cos x+cos(2x) gives
    |ζ(1+d+it)| ≫_c d^(3/4)(1+|t|)^−1/4,  0<d≤1.
At d=c₁(1+|t|)^−8, the derivative bound transfers half this lower bound to every smaller d by taking c₁ small enough. For larger d use the same displayed inequality directly. Combining with Laurent near zero proves the claimed polynomial variant of (6) and its two extra ζ bounds.

To absorb this loss, split the tails carefully. For |ξ|>√L absolute Euler sums are O(L^C/(pr)), by the same local majorization ignoring signs, including the two extra ζ factors. Fourier decay of G in ξ beats all L powers. In either tail one can integrate the compact s and log(t₀/T) tests against the last exponential in (5) before estimating the Euler product: for every K this gives the factor

    C_K δ/L · (1+|ξ|)^−K (1+δ|U−V|)^−K (1+|2U−V|/L)^−K.              (8)

Indeed s has length O(δ) and can be scaled by δ, while dλ=d log(t₀/T)/L and the differentiated height profile is integrable uniformly, including the moving smooth cutoffs. Derivatives of G in these variables are bounded. Formula (8) for fixed δ shows the large-ξ tail is o(1). For the remaining frequencies take T large enough that δL≥1. Since |U|+|V|≪|U−V|+|2U−V|, (8) absorbs the global polynomial loss with constants independent of δ. Thus (7) bounds the remaining integral uniformly. The two prime bands have bounded reciprocal sums. This proves (1).

## 6. Scope and axis check

At hv=0 the principal coefficient c_M(0)/φ(M) equals 1 even for M=1. Equations (2)–(3) used the full lattice, so the two complete axes enter as H+V−Z in the notation of Reciprocity. **Do not add that combination again.** If a different calculation has separately removed the axes, the principal part of the remaining hv≠0 expression is the full principal answer minus H+V−Z, with identical cutoffs required. Here the low-conductor proof uses the same full lattice, and every nonprincipal character vanishes on both axes by unit-group orthogonality.

This estimate controls the principal projection, not the full two-colour statistic. Nonprincipal large conductors remain. Transfer to the actual prime-only statistic retains the separate assumptions of NearFull. Reference for the nonstationary method: Google DeepMind formal-papers 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275, PaperLib/Analysis/Asymptotics/StationaryPhase1D.lean. The four-dimensional saddle, arithmetic splitting and Euler integration are paper arguments, not Lean verification.

