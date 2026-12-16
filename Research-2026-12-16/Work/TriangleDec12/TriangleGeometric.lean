import TriangleFullLocal
open Finset
namespace TrianglePrimitive
noncomputable section

theorem telescope_right (D E P Q R N M B H : ℕ) (w : ℕ → ℝ) :
    localPair D E P R N M B H w = localPair D E P Q N M B H w + localPair D E Q R N M B H w := by
  unfold localPair osc strip
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem geometric_tail (D E P N M B H k : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+P*2^k < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hp : 1 ≤ P) (hr : H ≤ P+1) (hes : E^2 ≤ N) (hps : P^2 ≤ N)
    (hC : 0 ≤ C) (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair D E P (P*2^k) N M B H (fun i => v (i+1))| ≤
      (9+4*C) * 4 * Real.log 4 * (2*Real.log N) * N * (2*((2:ℝ)^k-1)) := by
  let K := (9+4*C) * 4 * Real.log 4 * (2*Real.log N) * N
  change _ ≤ K * _
  induction k with
  | zero => simp [localPair,osc,strip]
  | succ k ih =>
    let q := P*2^k
    let r : ℕ := 2^(k+1)
    have qlo : P ≤ q := Nat.le_mul_of_pos_right _ (by positivity)
    have qr : P*2^(k+1) = 2*q := by unfold q; ring
    have rlo : 1 ≤ r := show 0 < r by unfold r; positivity
    have rhi : r ≤ N := by
      have a : r ≤ P*r := Nat.le_mul_of_pos_left _ hp
      change M+B+1+H+P*r < N at hn
      omega
    have npos : 0 < N := by omega
    have nr : N ≤ N*r := Nat.le_mul_of_pos_right _ rlo
    have ny : N ≤ N*r^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have ht := split_local D E q (P*2^(k+1)) N M B H N (N*r^2) (N*r) v C hm hn hb hh he hd hed hl
      (by omega) (by omega) qr.le (by omega) hes (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hps)
      (by omega) (by omega) nr (by rw [mul_pow, sq N, mul_assoc]) hC h0 hend hv hs
    have l : Real.log (↑(N*r:ℕ)) ≤ 2*Real.log N := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      have := Real.log_le_log (by positivity : (0:ℝ)<r) (by exact_mod_cast rhi : (r:ℝ) ≤ N)
      linarith
    have step : |localPair D E q (P*2^(k+1)) N M B H (fun i => v (i+1))| ≤ K * (2:ℝ)^(k+1) := by
      apply ht.trans
      unfold scaleCost
      calc
        _ ≤ (9+4*C) * (4 * Real.log 4 * (2*Real.log N) * (↑(N*r:ℕ):ℝ)) := by gcongr
        _ = _ := by unfold K r; push_cast; ring
    have old := ih (by omega)
    rw [telescope_right D E P q]
    apply (abs_add_le _ _).trans
    exact (add_le_add old step).trans (le_of_eq (by ring))

theorem beyond_root (D E P N M B H k : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+P*2^k < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hp : 1 ≤ P) (hr : H ≤ P+1) (hes : E^2 ≤ N) (hps : P^2 ≤ N)
    (hC : 0 ≤ C) (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2)
    (hk : (2:ℝ)^k ≤ Real.log N) :
    |localPair D E P (P*2^k) N M B H (fun i => v (i+1))| ≤
      16 * (9+4*C) * Real.log 4 * N * Real.log N ^ 2 := by
  apply (geometric_tail D E P N M B H k v C hm hn hb hh he hd hed hl hp hr hes hps hC h0 hend hv hs).trans
  have ln : 0 ≤ Real.log N := le_trans (by positivity) hk
  apply le_trans (mul_le_mul_of_nonneg_left (show 2*((2:ℝ)^k-1) ≤ 2*Real.log N by linarith)
    (by positivity : 0 ≤ (9+4*C) * 4 * Real.log 4 * (2*Real.log N) * N))
  exact le_of_eq (by ring)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.geometric_tail
#print axioms TrianglePrimitive.beyond_root
