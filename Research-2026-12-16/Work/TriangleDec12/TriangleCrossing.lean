import TriangleClipped
open Finset
namespace TrianglePrimitive
noncomputable section

theorem crossing (D E A P Q N M B H k : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (ha : A ≤ P) (hlo : P ≤ Q) (hhi : Q ≤ P*2^k)
    (hb : 1 ≤ B) (hh : 0 < H) (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hp : 1 ≤ P) (hr : H ≤ A+1) (hes : E^2 ≤ N-H) (hps : P^2 ≤ N-H)
    (hC : 0 ≤ C) (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2)
    (hk : (2:ℝ)^k ≤ Real.log N) :
    |localPair D E A Q N M B H (fun i => v (i+1))| ≤
      (4*(7+2*C) + 24*(9+4*C)*Real.log 4) * N * Real.log N ^ 2 := by
  have a := full_local D E A P N M B H v C hm (by omega) hb hh he hd hl hp ha hr hes hps hC h0 hend hv hs
  have b := clipped_bound D E P N M B H k Q v C hm hn hlo hhi hb hh he hd hed hl hp (by omega)
    (by omega) (by omega) hC h0 hend hv hs hk
  rw [telescope_right D E A P]
  apply (abs_add_le _ _).trans
  apply (add_le_add a b).trans
  unfold fullCost
  exact le_of_eq (by ring)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.crossing
