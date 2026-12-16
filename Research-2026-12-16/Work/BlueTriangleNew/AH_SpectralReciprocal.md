# Reciprocal-conductor localization and the exact full-family caveat

This addendum assumes Dirichlet GRH as in AH_SemiprimeAudit_LiftTail, with the same original prime, C_hi or C_mid, ε, and the simultaneous masks F,E of AH_SemiprimeAudit_LiftSupport. Use AH_SpectralLiftCollapse notation A=p^j a, s=ab, r=ac, g=(n,c)=(n,r), K=r/g. The equality for g uses (n,a)=1. This note concerns the j=0 branch (p∤A) unless explicitly stated. Do not delete the j=1 correction in a single s=1 statistic.

## 1. A uniform low-conductor cut in each actual sector

After the LiftSupport replacements, in the reciprocal character expansion of LiftTail §3 one can discard all characters of conductor

                  ρ ≤ K T^−δ

for any fixed δ>0 at normalized cost O(T^(−3δ/2+o(1))). This holds for s=1 alone, s>1 alone, or both. More generally one may select any subset of these characters depending only on a,c,g (and fixed exogenous cutoff parameters). Arbitrary dependence on the four analytic leaves is not claimed.

Indeed the multiplier expanded on the units modulo the squarefree K is e(−z/K). Each Fourier coefficient belonging to a primitive conductor ρ|K has absolute value √ρ/φ(K): CRT splits the Gauss sum into the primitive Gauss sum and c_{K/ρ}(1)=μ(K/ρ), times a unit phase. This includes ρ=1, and for K=1 the omitted set is empty. Since there are at most φ(ρ) characters for that conductor, the total absolute coefficient cost is

   ≤ τ(K) (K T^−δ)^(3/2)/φ(K)
   ≤ T^o(1) √K T^(−3δ/2).

The four analytic leaf bounds and the t bound in LiftTail (3) are uniform in the character, with the unit restriction against the FULL K retained by the zero extension even for induced characters. The F modulation in LiftSupport does not change this uniformity. Thus the old cost T^o(1)/(acg√U) is multiplied by T^(−3δ/2); summing g|c and all a,c, dyadic t≈U and remaining boxes costs only T^o(1). For s=1 fix a=b=1; for s>1 subtract that case from the unrestricted sum. For example on the s=1 branch with E(u_t)E(u_g), one has u_c≥.20−2η and K≥T^(.20−4η), so the surviving reciprocal conductor there is truly large, ρ>T^(.20−4η−δ).

## 2. What happens when the s restrictions are dropped

The individual-sector estimate must not be interpreted as a remaining nontrivial large-K obstruction in the uncut aggregate. Before the F mask all K>1 terms vanish in the combined family by LiftCollapse (2), even retaining E(u_t), E(u_g), E(u_{tg}), since g=(n,r) is independent of the allocation of r between a and c. This is a signed cancellation between different s. It holds for each j separately. With F present, whenever pb/r≥T^(.5−η), every allocation still has F=1 since q/c=pb a²/r. The same exact cancellation therefore holds on this set. A possible failure of the cancellation requires

 r>pb T^(−.5+η),    pbr≥T^(1−ε/2)/2,
 hence r>2^(−1/2) T^(.25+η/2−ε/4),   bt<√2 T^(.05−η/2+ε/4).

The second inequality follows from w(nd/(Tpbr)) with n≥1, not merely from the original H lower bound. Moreover the TOTAL over K>1 in the combined family (both j) with the smooth F,E masks is o(1): the full replacement costs o(1) by LiftSupport, and its effect on K=1 is also o(1). To see the latter, E removals with K=1 fixed in j=0 use the g,t savings of LiftTail §3 exactly as in LiftSupport. For j=1, K=1 means c|n and (n,a)=1; because g=c, the condition K=1 is equivalent to a=1 and c|n. In this part one cannot simply invoke cancellation over a|s. Instead note that K=1 is equivalently r|n and (n,a)=1, hence only allocation a=1. For j=1 the phase now has modulus b=s. Its principal d projection is μ(b)/φ(b), with the extra 1/(p−1); the nonprincipal error is bounded by LiftTail §2 even with this restricted single allocation. The principal costs O(T^o(1)) before the t,g savings: summing n divisible by c brings 1/c, and for the t-long cut the μ(t)/φ(t) estimate of LiftTail §2 applies also with fixed b,c and (t,bc)=1. The g-long cut uses c=g. Finally on K=1 the loss 1−F requires c=r>2^(−1/2)T^(.25+η/2−ε/4) by the preceding display, hence a large-g saving in both branches. All smooth t,g masks may be retained here. Thus the aggregated K>1 bound does not isolate a new cancellation of the physical first arm: K=1 recovers precisely the reduced physical gcd expression, and the useful low-conductor localization in §1 is for a genuinely split statistic.
