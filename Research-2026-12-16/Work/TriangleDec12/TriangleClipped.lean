import TriangleGeometric
open Finset
namespace TrianglePrimitive
noncomputable section

theorem clipped_tail (D E P N M B H k Q : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (hlo : P ≤ Q) (hhi : Q ≤ P*2^k) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hp : 1 ≤ P) (hr : H ≤ P+1) (hes : E^2 ≤ N) (hps : P^2 ≤ N)
    (hC : 0 ≤ C) (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair D E P Q N M B H (fun i => v (i+1))| ≤
      (9+4*C) * 4 * Real.log 4 * (3*Real.log N) * N * (2*((2:ℝ)^k-1)) := by
  let K := (9+4*C) * 4 * Real.log 4 * (3*Real.log N) * N
  change _ ≤ K * _
  have ln0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have k0 : 0 ≤ K := by unfold K; positivity
  induction k generalizing Q with
  | zero =>
    simp only [pow_zero,mul_one] at hhi
    rw [le_antisymm hlo hhi]
    simp [localPair,osc,strip]
  | succ k ih =>
    let q := P*2^k
    let r : ℕ := 2^(k+1)
    have qlo : P ≤ q := Nat.le_mul_of_pos_right _ (by positivity)
    have qr : P*2^(k+1) = 2*q := by unfold q; ring
    by_cases small : Q ≤ P*2^k
    · apply (ih Q hn hlo small).trans
      apply mul_le_mul_of_nonneg_left _ k0
      rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^k by positivity]
    have qlt : q < Q := lt_of_not_ge small
    have rlo : 1 ≤ r := show 0 < r by unfold r; positivity
    have rhi : r ≤ 2*N := by
      have a : 2^k ≤ q := Nat.le_mul_of_pos_left _ hp
      have b : Q ≤ N := by omega
      have c : r ≤ 2*N := by unfold r; rw [pow_succ]; omega
      exact c
    have npos : 0 < N := by omega
    have nr : N ≤ N*r := Nat.le_mul_of_pos_right _ rlo
    have ny : N ≤ N*r^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have ht := split_local D E q Q N M B H N (N*r^2) (N*r) v C hm hn hb hh he hd hed hl
      (by omega) (by omega) (by omega) (by omega) hes (by apply le_trans (Nat.pow_le_pow_left hhi 2); rw [mul_pow]; exact Nat.mul_le_mul_right _ hps)
      (by omega) (by omega) nr (by rw [mul_pow, sq N, mul_assoc]) hC h0 hend hv hs
    have l : Real.log (↑(N*r:ℕ)) ≤ 3*Real.log N := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      have hrN : r ≤ N^2 := rhi.trans (by nlinarith [show 2 ≤ N by omega])
      have z := Real.log_le_log (by positivity : (0:ℝ)<r) (by exact_mod_cast hrN : (r:ℝ) ≤ (N:ℝ)^2)
      rw [Real.log_pow] at z
      norm_num at z
      linarith
    have step : |localPair D E q Q N M B H (fun i => v (i+1))| ≤ K * (2:ℝ)^(k+1) := by
      apply ht.trans
      unfold scaleCost
      calc
        _ ≤ (9+4*C) * (4 * Real.log 4 * (3*Real.log N) * (↑(N*r:ℕ):ℝ)) := by gcongr
        _ = _ := by unfold K r; push_cast; ring
    have old := ih q (by omega) qlo le_rfl
    rw [telescope_right D E P q]
    apply (abs_add_le _ _).trans
    exact (add_le_add old step).trans (le_of_eq (by ring))

theorem clipped_bound (D E P N M B H k Q : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (hlo : P ≤ Q) (hhi : Q ≤ P*2^k) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hp : 1 ≤ P) (hr : H ≤ P+1) (hes : E^2 ≤ N) (hps : P^2 ≤ N)
    (hC : 0 ≤ C) (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2)
    (hk : (2:ℝ)^k ≤ Real.log N) :
    |localPair D E P Q N M B H (fun i => v (i+1))| ≤
      24 * (9+4*C) * Real.log 4 * N * Real.log N ^ 2 := by
  apply (clipped_tail D E P N M B H k Q v C hm hn hlo hhi hb hh he hd hed hl hp hr hes hps hC h0 hend hv hs).trans
  have ln : 0 ≤ Real.log N := le_trans (by positivity) hk
  apply le_trans (mul_le_mul_of_nonneg_left (show 2*((2:ℝ)^k-1) ≤ 2*Real.log N by linarith)
    (by positivity : 0 ≤ (9+4*C) * 4 * Real.log 4 * (3*Real.log N) * N))
  exact le_of_eq (by ring)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.clipped_bound

