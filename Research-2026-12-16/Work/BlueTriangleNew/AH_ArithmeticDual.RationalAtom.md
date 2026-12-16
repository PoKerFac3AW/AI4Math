# Arithmetic dual XVIII — a forced positive square with neither long prime nor zero in its definition

Use UpperG and Inner. Assume RH and strong AH only for the forced correlation and its consequences. The independent norm and deletion estimates below use just the stated weaker inputs. Let f be a smooth real function supported inside (.20,.30), ∫ f=1. For definiteness it can be nonnegative. The arguments also work for smooth f supported inside (0,θ), θ<1/2. Let G be real smooth supported compactly in (1−θ,1), one on 1−supp f. We can take θ slightly above .30 and below 1/3. Write L=log T, s=1/2+it, u_n=log_T n and E_w the average with w(t/(2πT))dt/(2πT) of UpperG. Let D₀ be a real smooth even bump supported in (−1,1), D₀(0)=1; D_δ(z)=D₀(z/δ). Use the explicit weights
    β_D = − μ(D) D f′(u_D)/(φ(D)L).
Define
    Y_δ(t)= Σ_{p prime, N<D, (N,D)=1}
         u_p G(u_p) β_D D_δ(u_p+u_D−u_N−1)
             (pD/N)^(−it) / √(pDN).                                  (1)
All three integers are <T; p exceeds D,N by a fixed power. There is no prime or free integer near T² in this formula. The claim is
    lim_{T→∞} E_w [χ(t) Y_δ(t) conjugate(Φ_T(t))] = +1               (2)
for every sufficiently small **fixed** δ, with χ the unit functional-equation factor from UpperG, Φ_T the actual phase of Stage102. In particular
    liminf_{δ↓0} liminf_{T→∞} E_w |Y_δ|² ≥ 1.                         (3)
The same theorem applies to the unit-mass C⁴ spline on [.20,.30] of ShortBias with θ slightly larger than .30. Indeed approximate it in C¹ by smooth tapers on a common slightly enlarged support where G is one (or use the limiting integral ∫G(1−u)f(u)du for the approximants). UpperG (5) and the separated rational mean square bound the L² error before multiplication by P_G by a constant times the derivative error; the same estimate holds directly for β_D. The fixed smooth G, K and translated kernel preserve that bound. Pass to (2) in first moment as above, without asking for higher derivative convergence. This G is a selected smooth sub-band, not the full Nyquist G_ε; likewise the centered d test in §2 is not the one-sided C_hi detector. The assertion is about concentration at log frequency 1 in the rational polynomial, not a frequency exactly equal to T.

## 1. Recovering the precise phase before taking the square

Fix a smooth K supported compactly inside (1,2), equal to one when its argument is within some fixed neighbourhood of 2−supp G. Take δ smaller than that neighbourhood. Let U_K be the actual sum of UpperG §1 and P_G the short prime polynomial. Apply the multiplier D_δ(u−2) to U_K P_G, using translations t↦t+h/L and kernel k_δ with ∫k_δ(h)exp(−iuh)dh=D_δ(u). The precise translated integral has weight k_δ(h)exp(2ih). It gives, in L²(E_w),
    [D_δ(Dfreq−2)](U_K P_G) = χ(t) Y_δ(t)+o(1).                      (4)
Here Dfreq denotes the Fourier variable in units L. In fact (5) of UpperG applies with the stated β_D in place of B_D by the Abel estimate there, because the reduced fractions D/N are separated by ≫T^−2θ. Squared error tends to zero by the diagonal estimate and smoothness of f. Replacing λ=log_T(t/(2π)) by 1 in the K argument costs o(1) by the same separated-frequency calculation (all fixed-order scaled height derivatives of the difference are O(1/L)). The fixed smooth P_G is bounded by the explicit formula and separation. On translations of bounded h, χ(t+h/L)/χ(t)=exp(−ih)+o(1) uniformly, so the multiplier is precisely D_δ(u_p+u_D−u_N−1) and the K factor is one there. For these replacements the L² estimates are uniform throughout each enlarged proportional height range. Integrate first on bounded h, then discard its complement by the Schwartz kernel and uniform translated L² bounds for |h|≤T^.05. For larger h use the polynomial trivial bounds and rapid decay. This accounts for the translations without assuming the full pD/N frequencies are separated.

On the other hand UpperG (7) gives
    U_K=−Φ_T conjugate(V)+o_{L²}(1),      V=Σ_n K(2−u_n) b̃_f(n)n^−s,
    b̃_f(n)=Σ_{d|n} μ(d) f(1−u_d).
At each fixed h the shifted phase Φ_T(t+h/L)=exp(−2ih)Φ_T(t)+o_{L²}(1) by Inner §1. Its error in the **first moment** against V P_G is o(1) by Cauchy using the bounded short norm of V and the uniform bound on P_G. Thus in (4), after testing against conjugate(Φ_T), the weight exp(2ih) cancels. At each such h the ordinary short mixed mean of P_G(t+h/L) conjugate(V(t+h/L)) has just n=p and tends to
    ∫ G(u) K(2−u) [−f(1−u)] du = −1.
The translated scalar mean is independent of h in the limit by smooth height averaging. Translation tails are handled as above; ∫k_δ=D₀(0)=1. The mixed mean is −1, and U_K has a further minus sign, proving (2). This is the same sign as the central contribution −2 in UpperG when the long prime is restored.

## 2. Checking the original d≈2 normalization

For the original long detector choose a smooth real cutoff C_ρ(v)=D₀((v−2)/ρ), ρ small, and put
    L_ρ=Σ_d Λ(d) u_d C_ρ(u_d) d^−s /L.
By Stage102 §2 and the reflected short norm,
    limsup_T ‖L_ρ+2Φ_T‖₂ ≪ ρ,       limsup_T |‖L_ρ‖₂−2|≪ρ.          (5)
Indeed the frequency-zero density contributes −2 and the two low prime packets have squared mass bounded by C∫₀^ρ u du. Proper powers cost o(1) in this norm. In UpperG (6) take the long-frequency weight D_δ(u_d−2) C_ρ(u_d), with ρ<δ, i.e. insert both cutoffs in the same signed sum. Moving D_δ from the long detector to U_K P_G costs o(1) for fixed parameters by smooth translation of w (or smooth Fourier decay on unequal frequencies). To justify the translation, the height derivative on w costs O(|h|/(TL)), all three tested norms on proportional heights are bounded as in §1, and the complement of |h|≤T^.05 is negligible by Schwartz decay. Therefore the original real scalar with these weights is
    Re E_w [ χ Y_δ conjugate(L_ρ)] + o(1).
The norm of Y_δ has a bounded limsup **uniformly in δ**: in (4) the translation kernel has constant L¹ norm independent of δ and U_K P_G has bounded norm at proportional heights. Hence (2),(5) give −2 as ρ↓0 after T→∞ at fixed δ. Direct Cauchy gives the same lower bound (3). This use of the d packet does not introduce an unaccounted high endpoint.

## 3. Independent deletions in the positive square

The original prime label p and the two rational labels have different functions. Since p>D,N, the fraction pD/N is reduced and its numerator has unique prime factor above T^θ. Thus equality of frequencies forces all three labels equal. More strongly, within a common p, different D/N pairs have log spacing ≫T^−2θ. The total contribution of common p is therefore its diagonal up to o(1). That diagonal is O(δ)+o(1) unconditionally: for fixed D,N the restricted harmonic mass of p is O(δ)+o(1) uniformly by the prime number theorem on the fixed positive log support, and
    Σ_D |β_D|²/D Σ_{N<D} 1/N ≪ 1
by the elementary divisor bounds of InnerProjection. All off-diagonal integrations for a common p use rapidly decreasing transforms of w, not a purported large sieve above its spacing range.

For any fixed η>0 the terms with N≤T^η have squared norm O(η)+o(1), assuming only RH and high-zero separation for the boundedness of P_G. To see this first restrict the rational sum before multiplying by P_G. Its mean square is bounded by
    Σ_D |β_D|²/D Σ_{N≤T^η}1/N +o(1) ≪ η+o(1).
Then apply the log-frequency multiplier D_δ(u−1) to its product with P_G. It has uniformly bounded norm by exactly the same translation argument as in (4), with no χ needed. All these bounds are uniform in the successive limits. The same estimate applies to the region D/N≤T^η by replacing the short harmonic interval. In particular deleting small denominators changes the lower bound on the norm by O(√η), not by the sum of absolute arithmetic coefficients.

For further precision, in the remaining square only p≠p′ and
    0<|pDN′−p′D′N| ≤ C T^{δ+κ} NN′
are needed, for any fixed κ>0, at negligible cost. This follows from the smooth weight transform restricting the log difference to T^−1+κ and (1) restricting the scale to T^{1+δ}. The surviving signed near pairs must account for at least one in the successive limit T→∞, δ↓0, η↓0. No claim is made that their Fourier weights are nonnegative individually, or that the independent diagonal and denominator estimates control them.
