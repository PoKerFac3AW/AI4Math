# Compatibility of physical parity and lift parity in the two primitive sectors

Use SpectralLiftCollapse and GateConductor with the actual prime witness, the spline f centred at .25, C_mid or C_hi. The exponents are fixed first; all numbers below are successive limits T→∞ then ε↓0. Assume ordinary RH and strong AH for the first-arm values, and Dirichlet GRH for the separate estimates involving the p-only lift. No half-grid is needed for the second-arm values. This is a compatibility statement, NOT a contradiction.

## 1. Two different integers

Write B=h/gcd(h,m), V=m/gcd(h,m), U=gcd(h,m). In the primitive lift q=p s, h=s c t, m=t n, (n,q)=1,
   B=s c/g,    V=n/g,   U=t g,    g=(c,n).
Thus on q=p the physical B may be odd with even c, precisely when g is even. In particular it would be incorrect to set the q=p contribution at odd B equal to zero by PrimeLift. Conversely, at even B on q=p one necessarily has c even and g odd.

For clarity the following exact coefficient table omits
   log p G_ε(u_p) Λ(d) log d C(u_d) w(Vd/(TpB))/(Tp L³),
the real part, and the common sum over U with (U,B)=1, (d,pBU)=1 and weight μ(U)f(u_B+u_U)/U. In both rows B is squarefree, (V,pB)=1, and inverse(p) or inverse(B) is taken modulo the indicated denominator.

  family                 first phase with weight                   second phase with weight
  all q=p s              μ(B)/B · e(Vd/(pB))                     μ(B)/B · e(Vd inverse(p)/B)/(p−1)
  q=p                    μ²(B)/(Bφ(B)) · e(Vd inverse(B)/p)       μ²(B)/(Bφ(B))/(p−1)
  s>1                    first row minus second                    first row minus second

The first row is SpectralLiftCollapse (5). For the second write c=gB,n=gV with (g,B)=1 in the s=1 lift before summing t. The factors involving g,t are μ(t)/(g φ(g) φ(t)), which sum over gt=U to μ(U)/U by SpectralLiftCollapse (4). If U is even, the part g even has coefficient
   Σ_{g|U, 2|g} μ(U/g)/(g φ(U)) = −μ(U)/U,
while the part g odd has coefficient 2μ(U)/U. These follow by factoring the two choices at 2. For odd U all g are odd. The formulas show explicitly why moving a parity test through the U contraction would be wrong. Removing d nonunits costs o(1) also in the second row, by the same elementary prime-power count as in LiftTail §1. The common U series then equals Z_B of LiftPrecision.

## 2. Physical parity in the first row

Here the first-arm odd and even B terms each have successive value −1 for either detector. We detail why the projection has weight 1/2 rather than a postulated independent parity.

Use LiftPrecision (2)–(3) and PhysicalGCD §2. The true first-arm value, with any fixed B parity selection, equals the height pairing of χ(t) R(t) P_G(t) with the conjugated d detector, up to o_ε(1). Here χ is the unit functional-equation phase and
  R(t)=Σ_{(B,V)=1} β_B K(1+u_B−u_V) (B/V)^−it /√(BV),
  β_B=−μ(B) B f′(u_B)/(φ(B)L),
with the same parity selection on B. The original coefficient before stationary inversion is −μ(B) f′(u_B)/(T p L⁴ φ(B)) times the unreduced log p and Λ(d) log d factors and smooth weights. We take K smooth compact inside (1,1.5), one on [1+ε/3,1.31]; the w support forces u_B−u_V≥ε/2−O(1/L). The height variable is t=2πT times the v-coordinate of PhysicalGCD; replacing its J by χ costs O(1/T) by Stirling and the bounded norms. The p polynomial is trimmed below .69 as in GateConductor; the d test is smoothly terminated above 2.35. No sharp mask in V is needed.

Write R_o for the odd B sum and R_oo for odd B,V. Put x=2^(−it). Uniformly in normalized L² on any fixed proportional height block,
   R_oo=(1−conj(x)/√2) R_o + o(1),
   R−R_o=−√2 x R_oo + o(1).
Indeed V=2V′ in the first identity and B=2B′ in the second; for the latter, V odd, β_{2B′} has factor −2 relative to β_{B′} before shifting f′ by u₂. The test shifts in K and f′ are O(1/L), with fixed ε. Their L² cost tends to zero by the same reduced-frequency separation as in LiftPrecision §3, using Σ_{B≤2T^.30} (B/φ(B))²/B≪L. Hence
   R_o=R/(2−√2 x)+o_{L²}(1)=½ Σ_{k≥0} 2^(−k/2) x^k R+o_{L²}(1).    (1)
This is an independent relation before applying the half-grid. It is not an identity of weighted means after dropping the x terms.

For every fixed k≥1 the corresponding x^k term in the height pairing tends to zero **under the half-grid**. By UpperG (5),(7), χ R=−Φ conjugate(V_f)+o_{L²}(1) for smooth f, where V_f has coefficients K(2−u_n) b̃_f(n), b̃_f(n)=Σ_{j|n} μ(j) f(1−u_j). The spline follows by C¹ approximation as in RationalAtom (2): uniformly bounded p,d tests for fixed ε and the separated norm of the rational side pay the error; the equality calculation below can first be made for each fixed smooth approximation supported inside (.19,.31). Reflect the d polynomial as in UpperG §4. Its centre has only n=2^k p; the negative arm has n=2^k p r, r a short reflected prime; the positive arm has n r=2^k p. These matches are exact in the limit by smooth height integration, because the single side n or 2^k p lies below T^(1−c_ε) for large T. In the first two cases the fixed prime 2 among the divisors gives |b̃_f(n)|≪_f 1/L by pairing squarefree divisors differing by 2. There are at most three distinct primes, and all matching weights have bounded harmonic mass (Σ_{p≤T} u_p/p≪1, and similarly for r). In the positive case r=p would require n=2^k, outside K; r=2 costs O(1/L). All other possibilities are impossible. For fixed ε the geometric tail of (1) is harmless by Cauchy with the bounded norms of R and the two detectors. Thus only the constant 1/2 multiplier remains. The ungated-in-B first arm has successive value −2 by Gate, proving the assertion for each parity.

## 3. The second-arm table and the open part

Put
   M_ε = ∫ f(b) G_ε(y)(1+b+y) C(1+b+y)db dy,      M=lim_{ε↓0} M_ε.
Thus M=0 for C_mid, and M=∫(2b+b²/2)f(b)db for C_hi. The second-arm successive values at BOTH odd and even B separately are
   all q=p s: M/2,       q=p: M/2,       s>1: 0.                     (2)

Indeed, for fixed p,B,V in the first row the unit average of e(Vd inverse(p)/B) over d is μ(B)/φ(B); this converts the first row's second weight to the second row's second weight. The nonprincipal d twists cost o(1) even with B parity imposed: on d≈D use GRH and character Parseval for relative cost ≪T^o(1)√(B/D), with D≫T^1.998; the extra 1/(p−1) leaves at most T^(.30+o(1)) total trivial cost. Restore d nonunits at negligible cost. For the second row use PNT as in PrimeLift §3 and Z_B from LiftPrecision (2). The d integral supplies B cancelling the explicit 1/B. In that formula the coefficient is now −B f′(u_B)/(L φ(B)) in place of −C₀(c) f′(u_c)/L. The harmonic V density with (V,B)=1 supplies the compensating φ(B)/B. More precisely for any fixed smooth test h supported on a bounded real interval,
   Σ_{(V,B)=1} h(u_V)/V = L φ(B)/B ∫₀^∞ h(v)dv + O_h(Σ_{j|B}(1+log j)/j).
This follows by Möbius inversion and the elementary harmonic integral estimate. The error is polylogarithmic in L by the same divisor-product bounds as LiftPrecision §1. Hence the measure on B is μ²(B)/(Lφ(B)), whose even and odd restrictions tend to half Lebesgue measure each: its Euler factor at 2 is 1+2^−z, and the full residue equals 1. Integration by parts in b as in PrimeLift §3 gives (2).

In the first arm at each physical parity the all-family limit −1 is known conditionally, but the q=p value X_T is not separately evaluated. At fixed ε followed by its removal the s>1 value is −1−X_T up to errors tending to zero in that order, **not** necessarily −1. For the odd B row, PrimeLift's odd-c estimate still holds with g=(n,c) odd and B=c/g odd: its §2 estimate was absolute after summing each fixed c,g, and the second phase only used an absolute harmonic upper bound. Thus q=p there can come from c even with g even. No disappearing family in the two parity descriptions has been identified with an incompatible nonzero requirement.

