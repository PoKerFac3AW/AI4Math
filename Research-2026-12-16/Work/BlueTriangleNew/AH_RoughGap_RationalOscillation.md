# RationalAtom — forced signed oscillation, and independent total variation at exactly the same order

Keep the smooth hypotheses of RationalHard and RationalCorner. Choose once
and for all 0<a₀<min supp f and a smooth G=1 on 1−supp f+[0,a₀],
still compactly supported in (1−θ,1). No test is changed from cell to cell.
Put V_T(δ)=Σ_{g,h}|Q[g,h]|. Then

   limsup_T V_T(δ) ≪ 1/δ                    (RH and high zero separation);
   liminf_T V_T(δ) ≫ 1/δ                    (RH and strong AH).        (1)

Here δ is fixed first and sufficiently small. Both statements also hold for
the genuinely distinct-prime near differences, since the total absolute
change is O(δ)+o(1) by RationalHard. The comparison is NOT a contradiction.

## 1. Conditional lower bound: opposite signs in adjacent cells

B_T(a,a) is exactly the square of RationalAtom for f_a(x)=f(x+a), since
the unshifted filter forces A>B. The integral of f_a is one, and G works
on the required translated supports simultaneously. For fixed δ,
liminf_T B_T(a,a)≥1 for each a∈[0,a₀] by RationalAtom (2) and Cauchy.
Its proof uses the neighbourhood of 2−supp G for the trajectory cutoff
K and the fixed gap of G from 1; thus the required upper threshold on δ
is common to all a. Equicontinuity at fixed δ makes the lower bound
uniform in a by compactness.

Fix a sufficiently large C and average λ uniformly over [Cδ,2Cδ].
Let m=floor(a₀/(2Cδ)), a_i=iλ, 0≤i≤m, and I_i=(a_i,a_{i+1}].
RationalCorner (2) holds uniformly on moving rectangles at fixed δ by
its strip variation bound and compactness. By the common nonnegative
spectral envelope H_T in RationalGCD,

  average_λ B_T(a_i,a_j) ≪ 1/C + o_δ(1),     i≠j.

Indeed the central frequency 1+(j−i)λ spends at most 2δ/|j−i| of
the λ interval within distance δ of any fixed frequency. No interchange of
a moving family with a nonuniform lower limit is needed.

On I_i×I_i the averaged signed mass is ≥2−O(1/C)−o_δ(1), from the two
positive corners. On I_i×I_{i+1} and its transpose it is ≤−1+O(1/C)+o_δ(1),
from the shared negative corner; the more distant negative corner only
helps. The rectangles are disjoint for each λ. Summing their signed
contributions with these orientations, then averaging, proves the lower
bound. This is an averaged grid statement, not a uniform sign assertion
for every λ or each individual gcd.

## 2. Independent upper bound: recover the mixed derivative before absolute values

Here is the detail needed beyond weak convergence of the signed layer
measure, which would NOT give an upper bound for total variation.

Use the exact expansion of RationalHard, with one modification:
insert D^(−1/L) N^(−1/L) in each polynomial and compensate in the
Fourier tests by replacing f'(a), H(b) with exp(a) f'(a), exp(b) H(b).
Leave D_δ unchanged. The local z,y now have the extra r^(−1/L) each.
One may extend all K₀ factors beyond T^θ₁ to infinity: on each side the
Taylor series has only positive additions apart from the constant term,
so any nonconstant term from these primes is killed by the original
support. For fixed T the product is absolutely convergent including its
Taylor majorant since Σ_r r^(−1−2/L)<∞. Small primes r<101 are still
imposed by the finite divisibility decomposition of RationalHard.

Write g=g₀d,h=h₀e with g₀,h₀ supported on r<101 and d,e on r≥101.
Use Δ₁,Δ₂ from RationalHard. Extract from the product of all large-prime
corrections the factor

   exp((-2+iΔ₁)u_d+(-2+iΔ₂)u_e) / (de)
     × ∏_{j=1,2} 1/ζ(1+(2−iΔ_j)/L).                               (2)

The residual M_{d,e,T}(t;ξ,τ,v,ξ',τ',v') is bounded by
C W(d)W(e), W(n)=∏_{r|n}(1+C'/√r). Indeed for r∤de the quotient of K₀
by the two local inverse-zeta factors is 1+O(r^−3/2). On r|d use
K_D divided by the extracted prime phase and amplitude, leaving
c_r²/(J conjugate(J')), and then divide by the local inverse-zeta
factors. On r^k∥e the corresponding quotient before division by those
two factors is

    (1−y conjugate(y'))/((1−y)(1−conjugate(y')) J conjugate(J')).

Both are 1+O(r^−1/2), uniformly also in k. The remaining finitely many
inverse-zeta denominators for r<101 are bounded.

For bounded Fourier parameters replace this residual by M_{d,e}^0(t),
the same product with modulation and damping set to zero locally (only
after the extraction). The replacement error tends to zero **in the
summed harmonic norm**

   L^−2 Σ_{d,e≤T^θ₁} (de)^−1 sup_t |M_{d,e,T}−M_{d,e}^0| = o(1),       (3)

with the usual coprimality and squarefree restrictions, by first truncating
at fixed primes R. The unmarked tail is O(Σ_{r>R}r^−3/2) times W(d)W(e).
The marked tail has the same bound after harmonic averaging, because
Σ_{n≤T^θ₁,r|n} W(n)/n ≪ L/r, by W(rm)≤W(r)W(m). Finite local convergence
is uniform in t by the unit circle and in k by the displayed formula.
This preserves the actual t dependence of the local factors.

Replace the inverse zetas in (2) by (2−iΔ_j)/L. This costs o_δ(1) in
summed absolute layer errors: on bounded parameters use (3), the Laurent
expansion, and the two short polynomial norm bounds of RationalHard.
For the tails first use the Laurent estimate for |Δ_j|≤L^.5, bounded
by (1+|Δ_j|)/L times a constant; outside this range use O(L) per inverse
zeta and Schwartz tails exactly as in RationalHard. All these estimates
are summable in g₀,h₀ since the true small-prime constraints cost
O(1/(g₀h₀)) and the primes are fixed.

For each term of the small-prime divisibility decomposition define
B^*_{d,e,T}(x,y) as B_T(x,y) with two changes: impose those small-prime
restrictions on both input polynomials, and insert M_{d,e}^0(t) into the
height average. These restrictions are on the two remaining labels on
each side; they commute with insertion of the large-prime factors.
Inverting the Fourier parameters now gives the individual contribution

    (de L²)^−1 ∂_x∂_y B^*_{d,e,T}(u_d,u_e)                            (4)

up to the summably negligible errors above. In fact differentiation
of exp((-2+iΔ₁)x+(-2+iΔ₂)y) supplies exactly the two factors from the
Laurent expansion, including the sign. The shifted compensating smooth
weights remove exp(−2x−2y) as well as the damping of the base labels.
H(u_N+y)=1 whenever the other restored masks are active. The function
M^0 is held fixed during differentiation. There is no replacement of
this factor by a constant or probabilistic expectation.

By Leibniz and Cauchy with the height cutoff, the absolute derivative
in (4) is bounded by

   C W(d)W(e)/(g₀h₀) · δ^−2 ∫_{|u−1+x−y|≤δ} H_{g₀,h₀,T}(u)du
        + W(d)W(e)/(g₀h₀) o_δ(1),

where these nonnegative envelopes have uniformly bounded integral.
Use exactly RationalGCD §1 on the restricted short inputs, scaling
them by √(g₀h₀) and taking Sobolev in x also for the f'' test. A
differentiated filter of order j≤2 costs O(δ^−j) without changing its
support. The extra small-prime restrictions come from a bounded number
of inclusion-exclusion terms and can only decrease the short diagonal.
The polynomial tails remain negligible even after the scaling.

Finally for each d and real u the permitted e have u_e in an interval
of length 2δ; hence Σ W(e)/e ≪ 1+δL there by the squarefree expansion.
Summing W(d)/d costs O(L), summing 1/(g₀h₀) costs O(1). Thus (4) costs
O(δ^−2(δ+1/L))+o_δ(1) in total variation, which proves (1).
The same inverse logarithmic width as the necessary oscillation therefore
appears even with the exact arithmetic coprimality retained.

