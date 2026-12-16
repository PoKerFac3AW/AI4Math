# Arithmetic dual XVII — a measurable correction square for the low-g part

Use the real-height weight E_w and notation of UpperG; put s=1/2+it. This note gives a **necessary numerical bound**, not an independent disproof. The norms of the short tests and their mutual inner products below are independent of AH. The asserted projections of the high-frequency observable are conditional on strong AH and RH. No estimate for the square of a long mixed product is inferred from an exact short product calculation.

## 1. A real moment to measure

Let 0≤K≤1 be smooth compactly supported in (0,1). Let G_ε be the Nyquist cutoffs on u>0, and let C_ε be smooth bounded between zero and one, zero for v≤1+ε, one from 1+2ε to 2, then smoothly zero by 3. Choose all edge cutoffs by fixed scaled smooth profiles. Define
    H = Σ_{p,d prime} K(u_d−u_p) G_ε(u_p) C_ε(u_d)
                   u_p u_d² p^−s d^−conjugate(s),     M=E_w |H|².   (1)
This trigonometric polynomial is an actual sample, not a random matrix. The factor u_d² and the absence of a further 2 are exactly from UpperG (6). In particular multiplication by g^−s tests d near gp with the original phase. Write [X,Y]=E_w X conjugate(Y). Use T→∞ first, then ε↓0, and finally exhaust (0,1) by K. All lower bounds on M use successive **lower limits**. Smooth frequency cutoff transitions need not commute with a simultaneous limit.

Let W(x)=1+x/2. For another smooth K₀ with compact support in (0,1), define the short model with its two individual prime frequencies smoothly trimmed below η>0:
    B= Σ_{p,q prime} K₀(u_p+u_q) W(u_p+u_q) R_η(u_p)R_η(u_q)
                            u_p u_q (pq)^−conjugate(s),
where R_η is zero below η, one above 2η. Pairs are ordered. Take η→0 **after** ε→0, before exhausting by K. We will prove, with K₀=K,
    [H,B] → −B₂,     [B,B] → B₂,
    B₂=2∫_{u,v>0,u+v<1} uv W(u+v)² du dv = 59/360.                (2)
In particular
    liminf M ≥ 59/360.
More precisely M−B₂ is asymptotically the actual nonnegative square [H+B,H+B] in the stated limits. An independent strict upper bound below 59/360 on even one suitable iterated subsequence would exclude the joint hypotheses. Equality in (2) concerns the projection, not an assertion H≈−B in norm.

## 2. The local identity and the two ends of the frequency interval

Here is the half-grid step used only to deduce a conditional projection. For a smooth test write Z(f)=Σ_γ∫f(u)exp(iuL(γ−t))du and let A(u) denote the positive-frequency prime measure with atoms u_p p^−s; extend it to negative frequencies by conjugate reflection. In compact frequency tests on proportional heights use
    Z=δ₀−A+o_L²(1)
by the smoothed explicit formula, including the smooth gamma density and negligible prime powers. This notation concerns weak testing, not pointwise values. Every **fixed** smooth tested Z has a uniform bound by spacing. Smooth prime tests away from zero have the same bound: the square-prime correction is bounded by the elementary prime harmonic estimate, the higher powers by absolute summation. Tests that cross zero smoothly are treated first by the full explicit formula. Purely one-sided tests restricted to very low positive frequencies can be controlled in L² by the ordinary short mean square.

For any smooth k supported strictly inside 0<x<1, take χ_ν equal to the convolution of 1_[−1,1] with a smooth even probability bump of radius ν. The local half-grid implies
    ∬ χ_ν(u) k(−u−v) Z(du)Z(dv) = 2 ∫ k(−v) Z(dv) + o(1).         (3)
Indeed after writing x=−u−v the inner kernel at a pair of zeros is the transform of χ_ν at their scaled difference. It vanishes on every nonzero multiple of π and has value 2 at 0. Both the scaled difference and the second ordinate relative to t have Schwartz decay from the two transforms, so separation and the bounded-window half-gap condition justify truncation and passage to the limit. The same calculation works with k multiplied by W or fixed modulations. When ν is small χ_ν is 1 at 0 and on −supp k. Therefore the two δ₀ cross terms cancel the right side exactly in the limit. The smooth tested A⊗A expression is zero up to o(1) in mean against any uniformly bounded multiplier. For a nonseparable test this follows by rapidly convergent Fourier separation, with the standard polynomial seminorm bounds from the explicit formula and spacing.

Write x=−u−v. In the limit ν↓0 split the integral into these parts:
* −x<u<0: the negative-negative product, denoted B₀, of two conjugated primes with sum of exponents x.
* −1<u<−x and 0<u<1−x: two mixed products of a positive prime r and a conjugated larger prime q with u_q−u_r=x and u_q<1. Denote their sum by R.
* 1−x<u<1: the positive prime p and the conjugated larger prime d with u_d−u_p=x and u_d>1. Denote this by H₀.

On this last part the involution u↦2−x−u preserves the product of the two Z factors in the local half-grid limit: it exchanges u,v and translates them by +2 and −2. Indeed upon interchanging the ordinates the extra factor is exp(±2iL(γ−γ′)), tending to one on each bounded local window. For smooth tests interior to the part the same two-variable Schwartz truncation as in (3) applies, and neither frequency meets zero. Thus the weight u_d=x+u on that part can be replaced by the average of x+u and 2−u, namely W(x). In particular for k=K, the actual H in (1) is equal in these tested limits to W H₀, where W acts before summing in x. Applying (3) with k=W K yields
    H + B₀[WK] + R[WK] → 0                                         (4)
in L², hence also in mean against any multiplier of bounded L² norm. Here and below k inside brackets is a test on the sum or difference x as appropriate.

For precision on sharp-looking boundaries in this notation, insert smooth one-variable edge cutoffs of radius ε at 0 and ±1 in each variable, sending T→∞ first. Only one edge at a time can occur because x stays in a compact subset of (0,1); the fixed smooth remaining coordinate may be tested against a cutoff identically one on its relevant interval. Edge pieces touching ±1 have limiting L² norm O(√ε) for the individual prime packet by Stage102 (6) and its no-atom argument at 1, and those touching zero have norm O(ε) by the short mean value. The other coordinate stays a fixed distance from 0, so its smooth prime packet has a fixed **supremum** bound by spacing and the explicit formula. Hence the product error is small in L². For the initial smooth Z-to-A replacement the analogous L² conclusion uses the uniform bound for each fixed smooth two-sided packet (including at zero) from the explicit formula; a smooth symmetric packet around zero is subtracted before the one-sided splits. To see this also for nonseparable weights, on each edge separate the fixed smooth function of the two frequencies by Fourier inversion. The individual edge L² limits are unchanged by fixed unit modulations, and for fixed ε one can first pass to the limit by a polynomial seminorm majorant and rapid decay, then use the limiting bounds. The multiplier paired with these errors need only have bounded L² norm at fixed K. This also justifies replacing χ_ν by the trimmed interval (take ν comparable to ε), using the actual G_ε,C_ε, and applying the involution by first trimming away both ends. No L⁴ endpoint statement for the mixed product or interchange of endpoint and height limits is needed.

## 3. The independent quadratic calculations

Take the multiplier conjugate(B) in (4), bounded at fixed η by smooth separation and the explicit formula (its two individual prime bands stay strictly positive). Then [R[WK],B]→0. Indeed with fixed edge cutoffs a matching would require p q r to be prime, and the single prime on the other side lies below T^{1−c_ε}. Comparable products are therefore also short, and the weighted height transform eliminates unequal integers to arbitrary powers. The order of limits from §2 then applies. This orthogonality does **not** give a value for [R,R]: the two products in that different calculation can both be long.

[B₀[WK],B] and [B,B] are ordinary short-product pairings, since the sum coordinate is in a fixed compact subinterval of (0,1). Integer equality gives two permutations for distinct primes; the repeated-prime correction is negligible. Prime harmonic convergence gives (2) on letting η↓0 and exhausting by K. In fact any fixed smooth pair weight supported at positive u,v,u+v<1 can replace the second test in (4). This proves a projection against a full family of real short polynomials, not a conjectural independence of prime phases.

## 4. Why the weaker thresholds for the linear f are .0381 and .10568

Let U=Σ_n K(u_n)b_f(n) n^−conjugate(s) with f(x)=(1−3x)₊ on x≥0. This is the short n side, so n=1 is absent. In the successive limits,
    [U,U]→5/2,          [U_pr,U_pr]→1/2+log 3,
    [H,U]→−25/81,       [H,U_pr]→0,                                (5)
where U_pr is the restriction to prime n. The norms are arithmetic, and the H pairings use (4). The matching against R is impossible since n r would be prime for n>1. The B₀ contribution is the integral
    −∫_{u,v>0,u+v<1} W(u+v)[1−f(u)−f(v)+f(u+v)]du dv
      =−2/3+(5/2)I−3I₁−I₂=−25/81.
Repeated primes cost o(1) first under smooth interior restrictions and then by the edge bounds. At a prime, b_f(p)=min(3u_p,1), giving the second norm. The real normalization is as in (1): with K² in the g coordinate, [H,U] is the d-above-1, low-g pairing of UpperG (6), with the prime d cutoff shown here. No assertion is made that individually labelled slices on a boundary can be discarded in absolute value.

For completeness the first norm follows from the short coefficient law
    Σ_n |b_f(n)|² δ_{u_n}/n  →  |f(0)|² δ₀ + (∫₀^u |f′(x)|² dx) du.  (6)
For f(u)=exp(−a u) and a second test exp(−b u), a,b>0, the Laplace transform of the cross-coefficient measure at s>0 tends to (s+a)(s+b)/(s(s+a+b)) by the elementary prime Euler product: the coefficient is ∏_{p|n}(1−p^{−a/L}) and the local first-order terms integrate to ∫(1−e^−au)(1−e^−bu)e^−su du/u. This gives (6) by polarization for finite sums. For smooth f approximate on a fixed compact interval in C^m by exponentials as in UpperG §3. The norm bound needed for continuity follows either from Ratio (M) and the short mean value on a fixed support below 1, or the elementary estimate
    Σ_{n≤T} |∏_{p|n}(1−exp(iξu_p))|²/n ≪ (2+|ξ|)^C
by Euler multiplication, splitting at u_p=1/(1+|ξ|), and Fourier inversion of a fixed compact extension.

For the linear corner one can use a separate direct argument avoiding any regularity extrapolation. Expanding the square with the unrestricted exponential test exp(−s u_n), s>0, yields the exact identity
    Σ_n |b_f(n)|² n^(−1−s/L)
     = ζ(1+s/L) Σ_D φ_{1+s/L}(D) |Σ_{D|h} μ(h) f(u_h)/h^{1+s/L}|²,
    φ_z(D)=D^z ∏_{p|D}(1−p^−z).
Indeed expand the lcm denominator using (h,k)^z=Σ_{D|h,k} φ_z(D). The inner sum is D^−1 times the B_D of UpperG §1 for the modified taper f_s(x)=e^−sx f(x). Thus by that same Abel argument the limit is
    (1/s) ∫₀^∞ e^sx |f_s′(x)|² dx
     = |f(0)|² + (1/s)∫₀^∞ e^−sx |f′(x)|² dx.
In this step ∏_{p|D}(1−p^−1−s/L)/(1−1/p) tends uniformly to one for D≤T^θ by the prime-divisor bound in UpperG §1. This proves (6) by Laplace convergence also for the actual corner. For the first norm integrate its continuous density over (0,1): 9∫₀^{1/3}(1−x)dx=5/2.

Hence testing first against U and then against U−U_pr yields respective lower bounds on the **same** M:
    (25/81)²/(5/2) ≈ .038104,         (25/81)²/(2−log 3) ≈ .105681.
The short semi-prime detector (2) raises this to .163889. All three are necessary lower bounds. In particular these tests do not yet supply the independent upper bound or a conflicting value of [H,B].
