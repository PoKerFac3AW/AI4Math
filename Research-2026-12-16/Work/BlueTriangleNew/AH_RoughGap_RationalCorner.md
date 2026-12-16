# RationalAtom — the two-filter coupling and exact recovery of the corner

Use RationalGCD and RationalHard, with the same hypotheses. For x,y≥0
define B_T(x,y) as the original positive square with f'(u_D) replaced by
f'(u_D+x), centre 1 replaced by 1−x+y, and with unrestricted reduced
A=D,B=N≤T^θ (drop N<D). Thus a typical filter is
D_δ(u_p+u_A−u_B−1+x−y). The weights outside the two changes are original.
In particular B_T(0,0)=Q[1]. B_T is supported strictly inside x,y<θ in
the quadrant: on support u_B+y<u_A+x<θ by the strict gap between G and 1.
For fixed δ its derivatives of any fixed order are uniformly bounded as
T→∞ by rational spacing before multiplication, boundedness of P_G, and
the translation argument; each filter derivative may cost 1/δ.

For any smooth test Φ on the square, the full signed answer is

 Q[Φ(u_g,u_h)] = Φ(0,0) B_T(0,0)
      + ∫ Φ_x(x,0) B_T(x,0) dx + ∫ Φ_y(0,y) B_T(0,y) dy
      + ∬ Φ_xy(x,y) B_T(x,y) dx dy + o_δ,Φ(1)
    = ∬ Φ(x,y) ∂_x∂_y B_T(x,y) dx dy + o_δ,Φ(1).                    (1)

Integrals are on the positive quadrant. No limiting existence for B_T is
assumed. More concretely for fixed a,b∈[0,θ],

 Σ_{g≤T^a,h≤T^b} Q[g,h] =
     B_T(0,0) − B_T(a,0) − B_T(0,b) + B_T(a,b) + o_{δ,a,b}(1).     (2)

The last two identities explain why the δ^−2 of RationalHard cannot be
removed by simply integrating by parts in the Fourier kernel. Writing
B_T(x,y)=C_T(x,x−y), the density equals −C_{xu}−C_{uu} at u=x−y,
with the **minus** second derivative in relative modulation. Its boundary
at the origin gives back the very squared norm to be bounded.

## Proof

For the test exp(iξu_g+iτu_h), expand using λ_ξ, λ_τ of RationalGCD.
For each admissible d,e, that note's exact restricted square differs from
μ²(d)(d/φ(d))² B_T(u_d,u_e)/(de) by at most

    C (d/φ(d))²/(de) · [ (Σ_{r|de, prime}1/r)^{1/2} + o_δ(1) ].

This is norm Cauchy on the terms omitted by extra coprimalities. With the
absolute divisor weights this error tends to zero as shown there. One may
also delete (d/φ(d))², the squarefree restriction and (d,e)=1 at vanishing
cost: the errors are majorized using Euler products by a constant (at fixed
ξ,τ) times sums over r of O(r^−2) whose individual terms tend to zero.
For instance expand (d/φ(d))²−1 over nontrivial squarefree divisors or
use 1−(φ(d)/d)²≤2Σ_{r|d}1/r. Thus the required expression is
the integral of B_T against the product of the two measures
ν_{ξ,T}=Σ_d λ_ξ(d)δ_{u_d}/d, restricted to the compact support.

On the positive half-line these measures converge locally weakly to
δ₀+iξ exp(iξx) dx. Indeed for real z>0 the transform is
ζ(1+(z−iξ)/L)/ζ(1+z/L) → z/(z−iξ). Absolute transforms are bounded for
fixed ξ,z by ∏_r (1+|ξ|u_r/(r^{1+z/L}−1)) ≪_{ξ,z}1 by Mertens and partial
summation. Multiply by exp(−x) and map x↦exp(−x); the moments including
order zero converge and polynomial approximation on [0,1] proves the
claim. Products work identically. Uniform equicontinuity of B_T at fixed
δ allows these moving tests by compact approximation, since restricted
total variations are bounded. Expanding the two limiting measures gives
(1) for exponentials, then Fourier inversion on a smooth compact extension
gives (1) by the polynomial domination of RationalGCD. Two integrations
by parts use vanishing at the upper edges only; at 0 they contribute all
three lower-dimensional terms displayed above.

To pass to the rectangle in (2), approximate its sides by fixed smooth
tests. A strip of width λ in either logarithmic coordinate costs
O_δ(λ+1/L)+o_δ(1) in total variation, by the individual bound in
RationalHard: for X≤n≤Y the sum of ∏_{r|n}(1+C/√r)/n is
O(1+log(Y/X)) by the same squarefree expansion. The continuous density
has the corresponding strip bound by uniform differentiation. Let λ→0
after T→∞ and use the fundamental theorem of calculus.

Finally, for 0<2η<θ take Φ a product of smooth cutoffs equal to 1 on
[0,η] and 0 on [2η,∞), bounded by 1 with derivatives O(1/η).
The last three terms in (1) together cost O(δ/η)+o_{δ,η}(1):
B_T is bounded by C times the H_T mass within δ of 1−x+y from
RationalGCD (plus a negligible tail). Integrate one derivative first,
using a length ≤2δ, then the other with bounded L¹ norm. Thus at
η≫δ the smooth microscopic portion reproduces Q[1] rather than
disappearing. At η≪δ it is O((η/δ)²)+o_{δ,η}(1) by RationalHard.
The intermediate dependence is the signed identity (1), not a positivity
argument on the separate Q[g,h]. This is a limitation of this gcd
approach, not an estimate contradicting strong AH.

