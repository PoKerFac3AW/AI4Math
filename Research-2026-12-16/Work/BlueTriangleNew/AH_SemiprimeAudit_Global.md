# Global no-gate value and an exact moving upper-gate target

Use Long, Complete and Unconditional for a fixed real compact C⁴ taper f on [0,θ], θ<1/2, allowing f(0)≠0. Keep ShortBias's common cutoff d≤T³. No GRH or spacing is required for the following arithmetic limit. If A_T(1) denotes

  L^−3 Re Σ_{g,l≥1, 2≤d≤T³} b(g) Λ(l) Λ(d) log d / d · ŵ(T(gl/d−1)),

then

  A_T(1) → f(0)/3 + ∫₀^θ (1+v) f(v) dv.                             (1)

## Proof

Take a smooth partition in u_d into low (u_d≤.99) and upper (u_d≥.98), with the upper function equal to one from .99 through 2.8. Any upper tail between 2.8 and 3, including the sharp cutoff, is negligible by the first part of Complete: its Taylor and Poisson step does not differentiate the d weight, and m≥1 with md≤2Th is impossible there. Denote the compact upper cutoff by ψ.

In the low piece nonzero gl−d has |T(gl/d−1)|≥T^.01, so contributes arbitrary-power decay by Schwartz bounds over polynomially many comparable labels; away from comparability use the same rapid tail as Long. At gl=d, if d is prime only g=1,l=d contributes. For d a proper prime power the absolute total is O(L^−3) by summing d^(−1+ε) log³d over prime powers with any fixed ε<1/2, absorbing divisor losses. Thus the low piece tends to

  f(0)∫₀¹ (1−ψ(x)) x² dx

by the ordinary prime number theorem and ŵ(0)=1.

For the upper piece the proof of Complete applies with the following minor changes. D≫T^.98, so M may exceed H and H need not grow. In Unconditional the nonunit bound R/D is still power-small, the PNT and Siegel–Walfisz costs still have D a fixed power, and t|m implies the same N=M/t≳1 on every nonempty box. The dyadic inequality DN≍TR/t≫TK is unchanged; the large sieve there does **not** require m distinct modulo H. At H=1 use just the principal density by the ordinary PNT. This includes the b=0 axis in the limiting integral of Complete §2. At fixed v=b−t, t≥0, the lower limit in b is now max(0,v). Hence the integral of −∂_b[(1−b+v)f(b)] is f(v) for v≥0 and (1+v)f(0) for v<0. With A(v)=(1+v)ψ(1+v), the upper piece is therefore

  ∫₀^θ (1+v) f(v) dv + f(0)∫₀¹ ψ(x)x² dx + o(1).

Addition proves (1).

## The signed remainder in the identical arithmetic normalization

Let A_T(G) insert G(u_l) in the same sum. For tapers where the Xu moments apply, in particular the finite six-uniform splines of ShortBias, AH_SpectralPhysical §1 and Nyquist under RH plus strong AH imply

  lim_{ε↓0} limsup_{T→∞} |A_T(1−G_ε) − (2∫f + 2f(0)/3)| = 0.          (2)

This follows by subtracting the gated value −f(0)/3−∫f+∫v f(v)dv from (1), **not** by applying the original contour independently to an unlimited witness. For a unit-mass spline supported on [.20,.30] centred at .25, (1) is 1.25, the gated target is −.75 and (2) requires 2. The upper-gate part then lies on u_l≥1−2ε, g≥T^.20 and u_d≥1.20−2ε−o(1) up to rapidly negligible tails. The full no-gate upper tail being negligible above 1+θ does not allow deleting the corresponding tail of (2): a cut of l changes the convolution. There is no estimate of (2) independent of the half-grid here.

