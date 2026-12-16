# Complementary removal of persistent-sign interiors

Paper lemma under RH, using the notation and estimates of AdaptiveShortLobes.md. At every retained scale it is possible to discard not just quick reversals but also the **interior** of a very long unchanging direction. This does not discard the edges of a long sign interval.

Let h be fixed, J=J_h as an integer sequence, and set D=Lh, with L≥16 and L≤h⁴. Use any collection of pairwise disjoint integer intervals I on each of which J has a constant weak sign (zeros allowed). Define w=0 off them, and on each I set
    w(n)=min(1,max(0,dist(n,ℤ∖I)/D−1)).
Thus w=1 at depth ≥2D and disappears at depth ≤D. Uniformly for the common smoothed difference a of AdaptiveShortLobes, or its unsmoothed version b,
    |Σ_n a(n) w(n)J(n)| ≪ N λ² L^{−1/4}.                               (1)
In particular take L=λ⁴ for N sufficiently large. Intersect the real nonzero sign components of AdaptiveShortLobes with the integers and use them as I. Then wJ=wV_h because a deleted short component cannot have depth D. Formula (1) of that note therefore remains valid with V_h replaced by (1−w)V_h and the same O(Nλ²) tolerance. What remains is confined to components of length >r_h and locations within 2λ⁴h+O(1) of a zero. For the enlarged j→∞ grid test one can take L=(λ/√j)⁴, at total extra error O(√j Nλ²)=o(j Nλ²). These are support restrictions only, not a bound on the surviving sum.

## 1. A monotone primitive with controlled mass

Write P=√(Nh)λ. Directly from PrimeOddResponse,
    K(n)=h^{−1} Σ_{0≤k<h} Σ_{−h≤t<h} G_h(n+k+t),
    ∂K=J,      ‖K‖₂≪hP,      ‖J‖₂≪P.
K is monotone (not necessarily strictly) on I including the first additional point to its right. For the core C_I={n∈I:dist(n,ℤ∖I)≥D/2} let m_I=Σ_{n∈C_I}|J(n)|. If C_I=[u,v] is nonempty, m_I=|K(v+1)−K(u)|. At either endpoint u or v+1, the absolute value of K is at most O(D^{−1/2}‖K‖_{ℓ²(I)}): in at least one direction by monotonicity it stays at least as large in absolute value for ≫D indices still in I. Hence
    Σ_I m_I² ≪ ‖K‖₂²/D ≪ hP²/L.                                            (2)
Choosing finite I suffices because J has compact support; the same estimate for infinite sign intervals follows by taking limits.

## 2. Low and high frequencies use different information

Put s=⌊hL^{−1/4}⌋≥1. Use the symmetric averaging operator M_s and let B=M_s², meaning composition. The convolution kernel has support [−2s,2s], ℓ² norm O(s^{−1/2}), and its unit difference has ℓ² norm O(s^{−3/2}) by the explicit triangular weights. For n with w(n) or w(n+1) nonzero, B J(n), B J(n+1) only see points in a single C_I since 2s+1≤D/2. Applying the kernel norm and (2), first per interval and then summing squares, gives
    ‖w B J‖₂ + s ‖∂(w B J)‖₂ ≪ s^{−1/2} (Σ_I m_I²)^{1/2}
                               ≪ P √(h/(Ls)).
Here |∂w|≤1/D and s≤D. By the short-window dual bound (2) of AdaptiveShortLobes, the pairing with a costs O(Nλ² h/(s√L)).

For the high-frequency part use the centered second difference calculation of AdaptiveShortLobes §3 at radius s before applying w. Since 1−M_s²=(1+M_s)(1−M_s), this gives
    ‖(1−B)J‖₂ + s ‖∂(1−B)J‖₂ ≪ s √(Ns) λ/h.
Multiplication by w preserves this estimate up to an absolute factor. The same dual bound charges O(Nλ² s/h). Adding and using s comparable to hL^{−1/4} proves (1). The restrictions on h in AdaptiveShortLobes imply L=λ⁴≤h⁴ for all sufficiently large N.

The taper is important: no arbitrary hard cut at depth D is asserted. Nor is an entire long component negligible simply because its deep interior can be dropped.