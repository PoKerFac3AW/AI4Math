# Exact conditional phase recovery by a short-prime rational microbox

This is a necessary condition, NOT an AH refutation. Use Stage102's phase Φ and UpperG's χ, K, λ, and average E_w. Assume ordinary RH and strong AH for the phase conclusion. All tests are smooth. Choose 1/2<x<1 and η>0 with 10η<min(x−1/2,1−x); for instance x=.65, η=.005. Let G≥0 have integral one and support inside (1−x,1−x+η). Let f be zero below x−4η, rise smoothly to one by x−3η, stay one up to x+η, and descend smoothly to zero by θ=x+2η. Let D_δ(z)=D₀(z/δ), with D₀ supported in (−1,1), D₀(0)=1, 0<δ<η/4. Define

 Y=∑_{p prime, D>N≥1, (D,N)=1} u_p G(u_p) β_D D_δ(u_p+u_D−u_N−1)
                       (pD/N)^(−it)/√(pDN),    β_D=−μ(D) D f′(u_D)/(L φ(D)).

Then limsup_{T→∞} E_w |χY−Φ|² ≪_{f,G} δ. In particular for any two such boxes with the same w, even disjoint, their unmarked complex mixed mean E_w Y₁ conjugate(Y₂) tends to 1 in the successive limits T→∞ then δ↓0, and E_w |Y|² tends to 1. The actual labels satisfy

 x+η<u_D<x+2η,     3η/4<u_N<13η/4,     1−x<u_p<1−x+η.

The rising derivative is excluded by the relation u_D≥u_p+u_D−u_N−u_p≥x−η−δ. Thus N<p, even though D is now larger than p.

## 1. Why the long D is legal

Choose K supported inside (1+x−2η,1+x+η), equal to one on the closed η/3-neighbourhood of 2−supp G. UpperG (5) applies to this specific U_K even though θ>1/2. Here are the changes needed in that proof.

* The direct and functional-equation translations use a fixed smooth test. On |h|≤T^.05 the Stirling error times the convexity bound times the crude mollifier norm is O(T^(−.9+1/4+θ/2+o(1)))=o(1), and the Schwartz tail and contour side bounds still have only polynomial costs. More explicitly, truncate the translated Mellin integral at ±T^.05, shift to absolute convergence on its respective side as in UpperG, then extend back on the shifted line; truncation costs arbitrary powers since the translated test has Schwartz decay there up to a fixed power of T. No large-height pole lies within those rectangles.
* Reduction of the common divisor gives B_D exactly as in UpperG §1, with no independent cutoff on that divisor. Its Abel estimate only uses D≤T^θ and ∑_{l|D prime} log l/(l−1)=o(L), valid for any fixed θ. Thus B_D=β_D+o(1)·|μ(D)|D/(Lφ(D)) uniformly, since f is smooth.
* The mask forces N≤T^(4η+o(1)) even before replacing λ by 1. Distinct reduced D/N therefore have log separation ≫T^(−x−6η−o(1)). Smooth integration by parts makes the off-diagonal negligible to every power (the scaled derivatives of the λ mask are bounded). The squared coefficient norm is O(1) by ∑_{D≤T^θ}(D/φ(D))²/D≪L and ∑_{N≤T^(4η+o(1))}1/N≪L. Thus B_D→β_D and λ→1 cost o(1) in L² on proportional height intervals. There is no inverse stationary sum over a long arithmetic d in this proof.

Multiply by the uniformly bounded P=∑_p u_p G(u_p)p^−s and apply the frequency filter D_δ(Dfreq−2) as in RationalAtom §1. Translation by h/L contributes e^(−ih) to χ up to o(1) on bounded h; K is exactly one on the retained labels. This gives χY+o_{L²}(1). In the other direction UpperG (7) gives U_K=−Φ conjugate(V)+o_{L²}(1), with
 V=∑_n K(2−u_n) b̃(n)n^−s,     b̃(n)=∑_{d|n}μ(d)f(1−u_d).
This latter reflection uses only a fixed smooth f and fixed compact K in (1,2), via the finite smooth approximation of UpperG §3 and the ratio bound (M); it does not use θ<1/2. In particular it is a statement about the whole U_K. To move Φ through the filter in L², at fixed h use Stage102 (4)'s phase translation with a qualification: the nearest zero need not be within bounded scaled distance uniformly. On heights with no zero within A/L, the measure fraction is O(1/A) in the large-T limit by the low-frequency explicit formula and a scaled test of bandwidth O(1/A) (details below). On the rest the phase error tends uniformly to zero. The product P conjugate(V) has bounded fourth moment by (M), the uniform P bound and the compact smooth two-label template for V. Hence Cauchy removes the exceptional set as A→∞. Translation tails for either representation cost o(1) as the translation truncation increases after T→∞, by uniform L² bounds on enlarged proportional intervals for |h|≤T^.05 and Schwartz decay against trivial polynomial costs outside. Consequently

 χY = −Φ · D_δ(Dfreq)[P conjugate(V)] + o_{L²}(1)                       (1)

at fixed δ. This is a full L² identity, not a first-moment projection.

For the exceptional-set claim, choose a fixed even smooth compactly supported spectral test H with H(0)=1. Use H(Bu) in Stage102 §3 with B large fixed. Its zero statistic has mean 1+o(1) and variance O(B^−2)+o(1) from the explicit formula and short prime norm. At distance ≥A/L from every zero, separation and the Schwartz inverse kernel bound its absolute value by O((1+A/B)^−2)+o(1). Choose B=√A and apply Chebyshev. All these bounds concern proportional intervals and require no quantitative rate in the half-gap approximation.

## 2. The two short labels give the full norm

In (1) the filtered product has terms p/n with |u_p−u_n|<δ. If n=pk with k>1 then u_k<δ, p>k and every divisor d|k has f(1−u_d)=0 whereas f(1−u_p−u_d)=1 by the plateau. Hence b̃(pk)=−∑_{d|k}μ(d)=0. For n=p one has b̃(p)=−1 and K(2−u_p)=1. These terms are constant and tend to −∫G=−1 by the prime number theorem.

All other ratios p/n are reduced, distinct, with log separation ≫T^(−2(1−x+2η)) since p,n≤T^(1−x+2η)<√T. Their mean square therefore equals the coefficient square sum up to o(1), by integration by parts. For each n the restricted prime harmonic mass ∑_{|u_p−u_n|<δ}u_p² G(u_p)²/p is O_G(δ)+o(1) uniformly by the prime number theorem. The other square sum ∑_n K(2−u_n)² |b̃(n)|²/n is bounded, either by the short mean and (M) or the harmonic Fourier product estimate of Gate §1 applied to f(1−·). This proves the claimed norm.

## 3. What the mixed condition still requires

For two disjoint p bands, exact equalities p₁D₁/N₁=p₂D₂/N₂ force N₁=N₂ since both fractions are reduced. Choosing disjoint N bands as well eliminates all equalities unconditionally (for example η₂=η₁/8 with both admissible). The mixed mean would still have to tend to 1 solely through unequal rational pairs. But their cross products have size T^(1+u_{N₁}+u_{N₂}+O(δ)); these exceed T, not the subcritical size in §2. Smooth height integration only discards differences exceeding O(T^(δ+κ)N₁N₂) for any fixed κ>0. Thus the separated calculation in §2 cannot be reused to assert an independent contradiction for these true pairs.
