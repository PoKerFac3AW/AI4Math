# A genuine two-colour double Type II region vanishes by a joint Poisson vector field

Paper proof. No AH, RH, GRH, prime-pair model or zero statistics are used. Input notation is AH_SemiprimeAudit_TypeII.md §1 and AH_NewObservable.md: f_i on (.10,.15), f_j on (.35,.40), fixed 0<δ<.01, F(v)=∫W(y)e^(−iyv)dy, W even Schwartz vanishing to order ≥12 at zero. Keep both Dδ factors, both long colour cutoffs, all arithmetic weights and the full kernel, even on pq=rs. Write u_a=log a/log T and L=log T.

## 1. Exact component and result

In the b(m)Λ(n) half of Z_t, m,n>T^t, write m=ax, n=cy. Its exact coefficient is the sum over these labels of

    −μ(a)μ(c) log y,    a≤T^t,

by Σ_{a|m}μ(a)=0 and Λ=μ*log. On the other side use m'=a'x', n'=c'y', a'≤T^.28; first side t=.41. Thus q=acxy, s=a'c'x'y'. Set A=pac, B=ra'c'. We work on the bΛ by bΛ term only; in particular no prime-power correction P is silently dropped.

Take the part where

    ac ≤ T^.31,         ac a'c' ≤ T^.41,                             (1)
    x,y ≥ T^.42,        x',y' ≥ T^.69.                              (2)

Precisely: (1) can be sharp, but enforce (2) by fixed smooth functions of the four log coordinates supported there, e.g. cutoffs becoming one .005 above each threshold. On this support all m,n lower bounds are automatic. Any such weighted component, even with an additional arbitrary bounded coefficient depending only on p,r,a,c,a',c', contributes

    O(T^−1/2)                                                        (3)

to the normalized original C. The component is nonempty at the level of exponents: p≈T^.125, r≈T^.375, a=c=a'=c'=1, x,y≈T^.9375 and x',y'≈T^.8125 are interior. In this example all four smooth variables are shorter than T (the general support allows longer variables); the single-long-variable Taylor argument does not apply. No assertion is made for the whole double Type II expression.

## 2. Height truncation and individual Poisson modes

Use F with physical height t, integrating W(t/T)dt/T, so the phase is

    −t log(Axy / (Bx'y')).

It suffices to take t>0 by reversing signs for t<0. Insert smooth truncations to T^.8 ≤ t ≤ T^1.01, equal to one from 2T^.8 through T^1.01/2. Before any Poisson summation the absolute sum of all weights omitting F is ≪_ε T^(2+δ+ε), by divisor counting at each pair of products ≤T^(2+δ) and their inverse square roots. The low end costs an additional O(T^−2.6) by the order of vanishing and the measure; the high end is rapidly decreasing. This proves the claimed error for the ends.

Use smooth dyadic pieces t≈Y, x_j≈X_j, (x₁,x₂,x₃,x₄)=(x,y,x',y'). There are O(L⁵) choices. Smooth amplitudes after scaling to the dyadic pieces have uniformly bounded derivatives of every fixed order up to harmless powers of L, with constants allowed to depend on fixed test functions and δ. In particular no derivative falls on a Möbius coefficient or on (1). Apply Poisson to the four positive integer variables with the smooth weight extended by zero. With ε_j=(1,1,−1,−1) the exact phase of a Fourier mode is

    Ψ=−t log(A/B) + Σ ε_j(2π k_j x_j − t log x_j),   k_j∈ℤ.

Only k_j>0 with k_j X_j/Y in a fixed compact subinterval of (0,∞) need be kept, chosen large enough on both ends to include all stationary points. For example with supports [1,2] in rescaled variables use [1/100,100]. Outside it, the absolute phase derivative in x_j/X_j is ≫ Y+|k_j|X_j and higher derivatives are O_l(Y). Repeated one-variable integration by parts gives arbitrary powers of (Y+|k_j|X_j)^−1 for every bad index simultaneously; the other indices have polynomially many choices. Since Y≥cT^.8, summing all bad modes, all dyadic pieces and all outer labels costs O_M(T^−M) for any fixed M. This also handles a block admitting no positive modes.

## 3. Joint field instead of stationary-phase truncation

For a remaining mode change variables to z_j=2π k_j x_j/t. Each z_j lies in a fixed compact subset of (0,∞). The ±t log(t/(2π)) terms and constant ±t terms cancel **exactly** since Σ ε_j=0. With h(z)=z−1−log z, the phase is

    Ψ=t ( log(B k₁k₂/(A k₃k₄)) + Σ ε_j h(z_j) ).

Define a real field, in coordinates (t,z), by

    V=t∂_t − Σ [h(z_j)/h'(z_j)] ∂_{z_j}.

The quotient is smooth at z=1 by removal of a simple zero (it is (z−1)/2+O((z−1)²)). Hence on the compact supports all coefficients in (t/Y,z) and their derivatives are bounded. Crucially,

    VΨ = t log(B k₁k₂/(A k₃k₄)).                                   (4)

This equality also holds at the stationary points of the separate smooth variables. It avoids any assumption that the stationary-phase remainder is smaller than a near-diagonal frequency.

The integer B k₁k₂ is divisible by r. But r>T^.35 cannot divide A=pac by (1) and the disjoint colours, and each k₃,k₄ ≪ T^(1.01−.69)=T^.32 is smaller than r. Thus the integers in (4) differ. Moreover on the supports

    k₁k₂ ≪ Y²/(xy) ≪ Y² A T^(−2+δ),
    k₃k₄ ≪ Y²/(x'y') ≪ Y² B T^(−2+δ),
    AB ≤ T^(.15+.40+.41)=T^.96.

For distinct positive integers d,e one has |log(d/e)|≥1/max(d,e). Therefore

    |VΨ| ≫ T^(2−δ−.96)/Y ≫ T^.02.                                 (5)

This is an integer separation, not a statistical estimate.

Apply integration by parts repeatedly using V exp(iΨ)=i(VΨ) exp(iΨ). In scaled coordinates the transpose of V has bounded smooth coefficients; (VΨ)^−1 is a constant times 1/t, so its derivatives in scaled variables cost at most a fixed multiple of the same bound. Jacobians, the height weight, all cutoffs, log factors and original denominators are smooth on compact supports with derivative costs bounded by a fixed power of T independent of the number of integrations: in particular x_j=t z_j/(2πk_j) is comparable to X_j, and y^l W^(l)(y) is bounded for each l. Each iteration thus saves T^.02 up to a constant. All labels, good modes and volumes have only polynomial size, independent of the number of iterations. Compact support eliminates boundaries. Together with the height ends this proves (3).

## 4. Interface and limits

This allows a subtraction on the actual expanded two-colour sum, not on an absolute majorant: replace the weight of its bΛ by bΛ part by one minus the specified cutoff. The other parts are unchanged. More generally ac≤T^.31 is needed only to ensure r∤ac: it can be replaced by the exact indicator r∤ac. The same proof permits any fixed margin η>0 in AB≤T^(1−δ−η) if one restricts t≤T^(1+η/3) and ensures x',y'≥T^(1+2η/3)/r. In that version the original m,n restrictions must still be automatic or smoothly enforced. Denominator-size and divisibility hypotheses remain essential. This does not give a bound on the complement, a positive lower bound for the odd layer, or a disproof of AH.

GitHub reference inspected: google-deepmind/formal-papers at 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275, PaperLib/Analysis/Asymptotics/StationaryPhase1D.lean, oscillatory_integral_deriv_phase_mul_ibp and norm_oscillatory_nonstationary_ibp2_le, for the one-dimensional nonstationary integration-by-parts structure. The multi-variable field (4), repeated integrations and arithmetic support check above are paper arguments, not formal consequences already compiled from those lemmas.

