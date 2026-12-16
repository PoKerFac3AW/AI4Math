# A simultaneous deletion on both sides of the actual class transform

Assume Dirichlet GRH as in Adaptive and take its exact smooth boxes, q=p only, g=(c,n), π the parity of c/g. The correction J₁ is kept throughout. Let
   F(a)=e(−a/p) Z_{p,g,π}(a),    a∈(ℤ/p)×.
Suppress the dependence on p,g,π. This is the actual class discrepancy (not the modulated discrepancy). In particular Σ_a F(a)=0 identically. The full box to be estimated is
   Σ_{p,g,π} Σ_a e(a/p) F(a)
before taking real parts.

Choose, separately for each p,g,π, any E of at most R classes and any collection S of at most M nonprincipal multiplicative characters modulo p. Both sets may depend on the whole array. Let Π_S be the orthogonal character projection using counting measure on the unit group. Then replacing the full box by
   Σ_{p,g,π} Σ_{a∉E} e(a/p) [(1−Π_S)F](a)
has cost
   ≪ T^o(1) [√(PR)+ M]/(√T C).                                      (1)

The error bound is absolute over the outer p,g,π labels. In fact one may delete the sparse coordinates of the residual projected discrepancy with absolute values also over those coordinates. The estimate on the M complete character modes uses the full additive carrier, not the carrier restricted to Eᶜ. All tests and the primitivity of p are essential here.

## 1. Exact transform and order of the two operations

Define F̂(χ)=Σ_a F(a)χ(a), so F(a)=(p−1)^−1 Σ_χ F̂(χ) barχ(a). Adaptive §§1–2 give, before its Parseval step, uniformly for every nonprincipal χ,
   |F̂(χ)| ≪ T^o(1) √(DCN)/(g T P C²) ≍ T^o(1)/(g √(TP) C).
This uses DN≍TPC and, as in that note, g is dyadically unrestricted and summed harmonically. Since |Σ_a e(a/p) barχ(a)|=√p on every nonprincipal χ, complete projection of M modes costs at most T^o(1) M/(g P √T C) for this triple. Now take the sparse coordinates of the **remaining** F. By orthogonal contraction
   Σ_{a∈E}|[(1−Π_S)F](a)| ≤ √R ‖F‖₂.
Use Adaptive (1) and sum the complete-mode costs. This proves (1); a reversed ordering would require charging the incomplete Gauss transforms instead. There is no claim that restricting residues commutes with restricting characters.

## 2. A high-order-only obstruction and an orbit correction

For any fixed η>0, delete all characters of order at most T^(1/2−η) C. Indeed each order m must divide p−1, and there are at most m characters of order m since the character group is cyclic. The total number is ≤τ(p−1) T^(1/2−η) C; (1) saves a power. Simultaneously remove R≤T^(1−η) C²/P arbitrary classes of the residual. For example at u_P=.95, u_C=.25 one can eliminate all modes of order ≤T^.74 and each array's T^.54 largest remaining coordinates at power cost. This is an order restriction on characters already primitive modulo p, not a claim about their conductors.

In particular for each array choose a multiplicative subgroup H⊂(ℤ/p)× with index at most T^(1/2−η) C. The projection onto H-invariant functions is the orbit mean
   F_H(a)=|H|^−1 Σ_{h∈H} F(ha).
It consists of the characters trivial on H and is included in the order deletion above. Thus one may subtract this orbit mean on **all** unit classes before applying an arbitrary sparse deletion. Equivalently, for the complete carrier only, the replacement
   e(a/p) ↦ e(a/p)−|H|^−1 Σ_{h∈H} e(ha/p)
has the same power-small cost by self-adjointness. No claim that a fixed small subgroup meets the index condition is made.

More generally, even without a subgroup, take any probability weights ν_h on the unit group with Σ_h |ν_h|²≤1/J. The complete weighted carrier average Σ_h ν_h e(ha/p) can be subtracted at cost
   ≪ T^o(1) P/(√(TJ) C).
Indeed the ℓ¹ sum of |Σ_h ν_h χ(h)| is at most (p−1)/√J by Parseval and Cauchy. The resulting operator on F has norm at most one before subtraction, hence at most two afterwards, so (1)'s sparse cost remains valid. This includes a consecutive interval containing ≥J distinct unit multipliers whenever J≫P² T^η/(TC²). The mean subtraction does not imply that the residual has a small complete first harmonic. In particular the argument does not settle the even-c residue array or the s>1 sector.

