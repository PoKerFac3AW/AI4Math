# Arithmetic dual V — the two axes, their exact Poisson conversion, and the short transposed product

No AH, RH or prime-pair input. Use the averaged bΛ × bΛ term and the common smooth logarithmic extension of AH_ArithmeticDual.FullEquality §2 and AH_NewObservable.NearFull. This concerns the signed averaged component, not a statement about prime-power corrections or an unweighted count. Allow any additional fixed smooth compact mask in the original log variables, and in the first two dual log variables k,l. Constants may depend on this mask. No extra hard gcd or individual prime divisibility conditions are imposed.

Use positive height and e(u)=exp(2πiu); reverse all phase signs for negative height. First transform x,x' with e(kx−lx'), k,l>0. Write

    g=gcd(kB,lA),   M=kB/g,   N=lA/g,   h=My'−Ny,   (M,N)=1.

Let P(y,y') be the integral after these two transforms (including the height integral and the original smooth weights, at fixed other arithmetic labels). The two leading Fourier modes are selected with the fixed smooth z cutoffs of FullEquality; tails off stationarity cost arbitrary inverse powers as there. No premature truncation is made on h or on the next dual frequency v.

## 1. Exact axes

Fix an inverse d of N modulo M, so Nd=1 modulo M (for M=1 use d=0). The transformed sum over y,y' is exactly

    Σ_{h,v∈ℤ} e(−vhd/M) ψ(h,v),
    ψ(h,v)= (1/M)∫ P(y,(Ny+h)/M)e(−vy/M)dy.                       (1)

Indeed y≡−hd (mod M), and Poisson in that progression gives (1). All continuous weights are smooth with compact support at each T. Define the h-axis contribution by h=0 and all v, and the v-axis contribution by v=0 and all h. They overlap at (0,0); one must subtract the overlap once in inclusion-exclusion.

For fixed v, Poisson in h with integer index w gives exactly the pair of Fourier factors e(jy−j'y'), where

    j'=Mw+vd,      j=Nw+v(Nd−1)/M,      Nj'−Mj=v.

The Jacobian M cancels the 1/M in (1), and all integer solutions occur once, since (M,N)=1. Thus in four-frequency notation

    n=A l j',         m=B k j,         m−n=−gv.                     (2)

Here the full transform allows signed integer frequencies first. Nonpositive and off-stationary modes of y,y' are negligible even restricted to v=0 by the absolute nonstationary bounds of FullEquality §2. Therefore the v-axis is exactly the full equality of that paper up to negligible end and nonstationary errors. In particular it is O(δ) in limsup. This is not a statement about the intersection alone.

## 2. The other axis is also O(δ) without any denominator restriction

Sum all v at h=0 by reversing the progression Poisson. This is exactly the restriction By'k=Ayl, with y,y' positive integers. The stationary substitutions in x,x' alone are x=t/(2πk), x'=t/(2πl). They have opposite signatures. The combined stationary phase is t log(By'k/(Ayl))=0 on this axis. The change to the two z coordinates followed by the quadratic evaluation of FullEquality gives the leading inverse square-root factor 1/√(AB yy' k l), with an error O_δ(t^−1) times that scale on the stationary ranges. The shifted absolute Euler bound O(L^16) from AH_ArithmeticDual.Euler §2 applies with the labels below unchanged in sign counts, so the total error is o(1). The same extension covers all small real-variable endpoints. No stationary approximation for unequal integers is used here.

Set

    X=(u_a,u_c,u_l,u_y),      Y=(u_{a'},u_{c'},u_k,u_{y'}),
    α=u_p, β=u_r, λ_t=log(t/(2π))/L.

The exact equality is p∏ξ=r∏υ where X,Y are the log coordinates of ξ,υ. Both sets have the signs σ=(−1,−1,1,1) in the Euler transfer. The two Dδ arguments are

    G₁=α+X₁+X₂+X₄−Y₃+λ_t−2,
    G₂=β+Y₁+Y₂+Y₄−X₃+λ_t−2.

They coincide on the equality hyperplane. By Euler §3–4 we integrate the translated eight positive rays after taking one derivative for each of the eight negative pairings. This is a fixed-δ passage to the limit, with λ_t→1; the smooth amplitude includes u_y u_{y'}=X₄Y₄. Every ray or derivative direction adds the same amount to X_i and Y_j, hence preserves equality. Along these directions the increments of G₁ and G₂ agree. Their common coefficient matrix is

    [ 1  1  0  1 ]
    [ 1  1  0  1 ]
    [ 0  0 −1  0 ]
    [ 1  1  0  1 ].

In the negative (mixed) positions only four coefficients are nonzero: (1,4),(2,4),(4,1),(4,2). The positive positions include the four upper-left directions of coefficient +1 and two more transverse directions (3,3),(4,4). Thus after Leibniz expansion every integral has a uniformly smooth compact factor times the j-th ordinary derivative of Qδ(G₁), where Qδ(v)=D(v/δ)^2 and 0≤j≤4. For complex conjugate weights use |D|² in place of D².

Transfer those j derivatives by integration by parts in j **distinct** upper-left positive rays, since along each such coordinate ∂G₁=1. At zero keep the boundary term; in each branch the differentiated smooth factor stays uniformly bounded and at most those j ray variables have been set to zero. There is no boundary at infinity because all rays increase nonnegative coordinates and the log support is compact. Neither (3,3) nor (4,4) was used. Holding all other variables fixed, the remaining coordinate s₃₃ has coefficient −1, so Qδ is supported in a length ≤2δ in this variable. All remaining parameters are in a fixed box. This gives O(δ) even for every boundary branch. The integration over the two bounded prime bands and |W| does not alter the estimate.

It follows for all AB, with the stated fixed smooth profiles, that

    limsup_T |Σ_{h=0,v} e(−vhd/M)ψ(h,v) summed over outer labels| ≪ δ,
    limsup_T |Σ_{h,v=0} e(−vhd/M)ψ(h,v) summed over outer labels| ≪ δ.

It does not follow that the single (0,0) summand is negligible. A separate calculation is required for it, and a bound on nonzero h,v is still needed.

## 3. Why the transposed short product is not automatically a Near estimate

For fixed M,N the double transform of (1), with Fourier convention exp(−2πi⋅), is

    (1/M) Σ_{a,b∈ℤ} e(Nab/M) ψ̂(a/M,b/M),
    ψ̂(a/M,b/M)=M e(−Nab/M)∫P(−b,y') e(−a y')dy'.                  (3)

The first formula follows by summing residues mod M in both variables; the second follows by Fourier inversion in v, then h=My'−Ny. This is an exact mixed three-transform representation. In particular b=−y is negative on the actual support. The explicit additive phase in the first formula cancels the displayed one in the second; one may instead keep it by leaving the transformed integral in the h coordinate. One cannot count it as a second independent oscillation.

On a fixed physical height τ≈T, stationary ranges satisfy kx,lx',ay'≈τ/(2π) and My'≈Ny for contributing original real scales (on a smooth frequency packet these are comparabilities). Thus |ab|≈τM/N. Swapping the two sides when necessary makes this product O(T). But on the associated four-frequency scale n=gNa, and n/|ab|=gN/y≈gM/y'. Unlike the product, the last factor has no constant bound. For example take α=.125, β=.375, u_a+u_c=.575, u_{a'}+u_{c'}=.325 in the **original** labels and u_x=u_y=u_{x'}=u_{y'}=.65. These exponents meet the averaged masks (e.g. u_a=u_{a'}=.1) and total 2 on both sides. The first dual indices are of scale T^.35, the transposed product has scale T, yet n has scale T^1.40. This example checks scales, not the existence of any special prime tuple. Consequently (3) is not by itself a transfer to the n,m≤o(T log²T) range: one would need an additional estimate on the mixed phase and the remaining arithmetic labels.

All assertions here are on paper. The proof intentionally distinguishes the two complete axes, their intersection, and the residual away from both axes.

