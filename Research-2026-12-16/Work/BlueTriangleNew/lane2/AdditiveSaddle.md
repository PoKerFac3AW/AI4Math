# From each signed additive shell to a balanced entropy-phase zero sum
Paper derivation under RH, with the same E, η and λ=1+log N as MicrolocalRH.
This gives a direct shell-by-shell connection with the same-sign mechanism
of lane5/MellinPairs.md; it is not an independent proof of its missing bound.
All zeros are counted with multiplicity. Write T=exp((log N)^{2/3}),
H a power of two comparable to N/λ². Take N sufficiently large.

## 1. Direct endpoint check, with no illegal use of a cutoff lemma
Let E(t)=∑_{n≥1}(Λ(n)−1)η(n/N)e(nt), with η smooth, exactly one on [0,1],
zero on [2,∞). Put f(t)=e(−Nt)E(t)^2, e(t)=exp(2πit), |t|≤1/2.
The original ordered centered triangle is exactly
  tri = E(0)^2/2 + PV ∫ f(t)/(1−e(t)) dt.                    (1)
Indeed for any integer m the principal value of e(mt)/(1−e(t)) integrates
to +1/2 for m≤0 and −1/2 for m≥1. This follows from symmetry at m=0 and
subtracting adjacent m. Apply this to the finite polynomial f. Every term
with a+b≤N has η(a/N)=η(b/N)=1, so no artificial extension survives.

For |t|≤1/N we have E(t)≪√N and E'(t)≪N^{3/2}. This follows from the
B≤O(1) pointwise part of MicrolocalRH §2 on blocks L, with the derivative
inserting 2πix, costing O(L) on each block. Thus E(0)^2=O(N), and the
principal value on |t|≤1/N is O(N) by subtracting f(0) in the singular
part i/(2πt) and using f'≪N². Everywhere else the replacement
1/(1−e(t))=i/(2πt)+O(1) costs O(N log N) by Parseval and Chebyshev.

For comparison to the **zero-extended, uncut** Haar layers, D_h and
S_h=11+8e(ht)+2e(2ht) give exactly
  K(t)=∑_{h dyadic≤H} S_h D_h(t)^2/(12h)
      =[G(e(t))−G(e(2Ht))/(2H)]/[12(1−e(t))²],
  G(z)=22−36z+18z²−4z³.
This follows by telescoping (1−z)^4(11+8z+2z²)=G(z)−G(z²)/2.
At frequencies |t|≤1/N the integral of fK is O(N) by |K|≪H.
Since G(1)=0 and G'(1)=−12, on the complement K−1/(1−e(t)) is
O(1+1/(Ht²)). On 1/N<|t|<1/H use instead the common bound O(1/|t|)
from |K|≪H; (3) of MicrolocalRH on dyadic shells gives total
O(N log³(2N/H)). On |t|≥1/H, at dyadic shells |t|≈V/N up to N/4, the second error
costs O(N² log²(2V)/(HV)) by MicrolocalRH (3), summable to O(Nλ²).
The remaining fixed outer arc is harmless by Parseval. Thus
  tri = ∫ f(t) K(t) dt + O(Nλ²).
Here the input is zero for n≤0 from the start. In the exact coefficient
at N, D_h E acts by the two differences of positive-index boxes even at
i≤2h; the quotient 1/(12h) and the shifts M=N,N−h,N−2h are retained.
No clipped result requiring X≥2h+1 is applied at X=0.

For the saddle argument it is simpler to work directly in (1).
By MicrolocalRH (3) and dyadic summation, 1/N≤|t|≤2T/N costs
O(N log³(2T))=O(Nλ²) with weight 1/|t|. By MicrolocalHigh §2,
|t|≥1/(2λ²) costs O(Nλ²) by the same shells, enlarging the fixed
constants there if necessary. Hence we may work with smooth dyadic
bumps ψ(y/V), y=N|t|, supported on 1/2≤y/V≤2. Choose ψ∈C∞_c((1/2,2))
forming a dyadic partition of unity on positive reals and retain dyadic
T≤V≤N/λ². Any uncovered boundaries lie in the two just-paid regions.

## 2. Exact main term with uniform shell errors
Write g>0 for ordinates of zeros 1/2−ig. For each retained V put
  B_V = ∑_{g,g'≥V/λ²} ψ((g+g')/(2πV)) (g+g')^{-3/2}
           ·exp(i[(g+g')log((g+g')/N)−g log g−g' log g']).
This is finite. Uniformly for each shell,
  (i/(2π)) ∫₀^∞ ψ(y/V)e(−y) E(y/N)^2 dy/y
    = N√(2π) exp(3πi/4) B_V
        + O(N log²(2V)/λ + N log³(2V)/√V).                (2)
In particular the exact remaining condition, after adding the conjugate
negative arc, is
  tri = 2N√(2π) Re[exp(3πi/4) ∑_V B_V] + O(Nλ²).          (3)
The O(1) regular part of the Cauchy kernel was already paid globally.
Formula (3) needs cancellation only in this rotated real part.

Proof of (2). For y≈V and V≤N/λ² insert a fixed smooth factor χ(x)
vanishing for x≤3, equal to one for x≥4, in the definition of E, at O(1)
pointwise cost. Apply the same smoothed explicit formula as MicrolocalRH.
The pole cancels the smooth unweighted sum to O(1), using Poisson with
two integrations by parts, since the L¹ norm of (χ(x)η(x/N))'' is
uniformly bounded and |y/N|<1/4. The trivial zero sum is O(1).
All |γ|>100V together cost O(√N log(2V)/V) by the dyadic nonstationary
estimate there (use the support x≤2N, so 2πyx/N≤8πV). For smaller γ
the factor χ in the zero integrals can be removed at total cost O(1):
on x≤4 the logarithmic-variable derivatives are integrable against
x^{1/2} dx/x uniformly for |y/N|≤1/4, giving O((1+|γ|)^{-2}) per term.
Thus each remaining integral is N^{1/2+iγ} times
  ∫₀^∞ η(u)u^{-1/2+iγ}e(yu)du.

For γ=−g, 1≤g≤100V, use u=(g/(2πy))z. The phase in z is
g(z−log z) with stationary point 1 and second derivative g there.
Uniformly, the last integral is
  y^{-1/2} exp(iπ/4+i g−i g log(g/(2πy))) η(g/(2πy))
     + O(y^{-1/2}/g).
To check uniformity, localize to a fixed neighborhood of 1, where all
derivatives of the amplitude z^{-1/2}η(gz/(2πy)) are bounded. Standard
one-dimensional stationary phase gives error O(g^{-3/2}) before the
factor √(g/(2πy)). Off this neighborhood integrate twice using reciprocal
phase derivative z/(z−1); at zero the boundary terms vanish and the
remaining singularity is O(z^{-1/2}), while at infinity derivatives of
order j of the amplitude are ≪_j z^{-1/2−j} and the integrated remainder
is uniformly integrable. For γ positive the phase uses z+log z and
the nonstationary argument applies everywhere. Any bounded ordinates
|γ|<1 cost O(y^{-1/2}) each by scaling u=z/y and integrating once for
z≥1. Consequently, with
  A(y)=−√(N/y) exp(iπ/4)
      ∑_{1≤g≤100V} η(g/(2πy)) exp(i g−i g log(Ng/(2πy))),
we have |E(y/N)−A(y)|≪ √(N/V) log²(2V), by counting zeros per unit
interval. In L²(dy/y) on this shell, E(y/N) has norm ≪√N log(2V) by
MicrolocalRH (3), hence substitution of A in the square costs
O(N log³(2V)/√V). This avoids summing individual first-saddle errors
absolutely against a trivial estimate on the other factor.

The part A_low with g<V/λ² has L²(dy/y) norm
≪√N log(2V)/λ. Indeed η there is identically one, and inserting a
nonnegative smooth majorant of the shell in y/V gives
  ∥A_low∥² ≪ (N/V)∑_{g,g'<V/λ²}(1+|g−g'|)^{-2}
           ≪ N log²(2V)/λ²
by two integrations in log(y/V) and unit interval counting. Its square
and both mixed orientations therefore cost O(N log²(2V)/λ). This deletes
the small side *before* a stationary approximation to the pair kernel.

After squaring A−A_low the prefactor is −N/(2π) from i·exp(iπ/2),
and for s=g+g' the remaining y integral, apart from the fixed phase
exp(i[s−g log(Ng/(2π))−g' log(Ng'/(2π))]), is
  ∫ ψ(y/V) η(g/(2πy))η(g'/(2πy)) exp(i[s log y−2πy]) dy/y².
The unique critical point is y₀=s/(2π). Both η factors there are 1.
Uniform stationary phase after scaling y=Vz gives
  (2π)^{3/2} s^{-3/2} ψ(s/(2πV))
       exp(i[s log(s/(2π))−s]−iπ/4) + O(V^{-5/2}).
For s/V in a compact neighborhood of [π,4π], derivatives are uniform
and the critical point is uniformly nondegenerate, including where the
smooth bump vanishes. Otherwise twice integrate by parts to get O(V^{-3}).
There are O(V² log²(2V)) ordered pairs. This proves (2) including its
phase and sign; the upper truncation g≤100V is automatic in the main
term. The total errors in (2) are O(Nλ²), proving (3).

## 3. Why unit-bin counting still misses the logarithm
The bound from Cauchy on the first-saddle polynomials is
|B_V|≪log²(2V) (also directly from (2) and (3) of MicrolocalRH).
Summing this over V loses a logarithm. Both first saddles have the
same sign, and for g,g'≈V the second saddle stays inside the input
range: no nonstationary argument based on opposite signs removes it.
Even replacing sharp unit counts by the smooth first density alone is
not a proof: after factoring out exp(−i(g+g')log N), the variation
within a unit bin at the original phase is of order log N, not small.
In particular unit counts know nothing about the needed oscillation.

More precisely, on a compact balanced block where the bump is positive
the phase Φ has partial derivatives log((g+g')/(Ng)) and
log((g+g')/(Ng')), both −log N+O(1). Its Hessian is
  (1/(g+g')) [[−g'/g,1],[1,−g/g']],
of rank one. The radial direction is linear, not curved. On a
√V by √V box, after removing the two linear phases, the quadratic
variation is only O(1). A first moment count of ordinates in such boxes
only bounds the corresponding coherent sum by the number of points;
to improve this by treating the linear phases one needs control of
exponential sums over the actual ordinates with frequencies log N+O(1).
This is a limitation of this estimate, not an impossibility theorem
under RH. No Montgomery conjecture or independence assumption is used.

## 4. Comparison with the previous Mellin reduction
Write ρ_g=1/2−ig, s=g+g'. Stirling on the negative imaginary ray gives
  Γ(ρ_g)Γ(ρ_g') N^{-is}/Γ(2−is)
    = √(2π) exp(3πi/4) s^{-3/2} exp(iΦ)
        ·(1+O(1/g+1/g')).
Here Γ(ρ_g') denotes Γ(1/2−ig'), not a derivative. The exponential moduli
cancel and the denominator constant phase is −3π/4. On the exact domain
g,g'≥V/λ², s/(2πV)∈supp ψ, the error sums absolutely to
O(V^{-1/2} log³(2V)), since there are O(V log V) ordinates and
∑_{1≤g≤4πV} 1/g ≪log²(2V). Thus in (2) one may equivalently replace
√(2π)exp(3πi/4) B_V by this exact gamma ratio summed with **the same**
ψ and lower bounds. This is the conjugate orientation of lane5/MellinPairs
(R), which leaves the real part unchanged. Our cut is on the sum height
s/(2π)≈V, not the larger individual height; the two side conditions
are both ≥V/λ², and the upper cutoff comes from dyadic V≤N/λ² rather
than χ(s/Y). The ordered summation already includes both orientations.
The two reductions give the same triangle within the total tolerance
O(Nλ²) by their respective identities, not equality of individual masks.
The additional information here is the local formula (2) for each actual
smooth additive arc, with the stationary kernel and uniform comparison error.

