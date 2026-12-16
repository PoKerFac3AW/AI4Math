import TriangleFlip
open Finset
namespace TrianglePrimitive
noncomputable section

theorem flip_family (t : ℕ) (ht : 4 ≤ t) (w : ℕ → ℝ) (hw : ∀ i < t, |w i| ≤ 1) :
    |localPair (t^4) (2*t^4) (t^8) (2*t^8) (t^10) (t^9) (t^9) t w| ≤
      (6 * Real.log 4 + 1) * (↑(t^10:ℕ):ℝ) * Real.log (↑(t^10:ℕ)) := by
  have ht0 : 0 < t := by omega
  have grow (k : ℕ) : 4*t^k ≤ t^(k+1) := by rw [pow_succ,mul_comm 4]; exact Nat.mul_le_mul_left _ ht
  have a := grow 1
  have b := grow 2
  have c := grow 3
  have d := grow 4
  have e := grow 5
  have f := grow 6
  have g := grow 7
  have i := grow 8
  have j := grow 9
  norm_num at a b c d e f g i j
  let L := t^10 - (t^9+t^9+1)
  have hn : t^10=t^9+t^9+L+1 := by unfold L; omega
  have hc : L+t^9 < (t^8+1)^3 := by
    have hx : t^10 ≤ (t^8)^3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht0 (by decide)
    have hy : (t^8)^3 ≤ (t^8+1)^3 := by gcongr; omega
    omega
  have size : (t^9+min L (2*t^8)) * (t^9+(2*t^4)^2) * t ≤ (t^10)^2 := by
    calc
      _ ≤ (2*t^9)*(2*t^9)*t := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · omega
        · rw [show (2*t^4)^2=4*t^8 by ring]; omega
      _ = 4*t^19 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact grow 19
  have bound := switched_budget (t^4) (2*t^4) (t^8) (2*t^8) (t^10) (t^9) (t^9) L t w
    (by omega) (by omega) hn (by omega) (by omega) hw (by omega) (by omega) (by omega) le_rfl
    (by omega) le_rfl hc (by omega) size
  apply bound.trans
  have t4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have tpos : (0:ℝ) < t := by positivity
  have l0 : 0 ≤ Real.log (↑(t^10+t:ℕ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t^10+t by omega))
  have l1 : Real.log (↑(t^10+t:ℕ)) ≤ 11*(t:ℝ) := by
    have h : t^10+t ≤ t^11 := by have z : 4*t^10 ≤ t^11 := grow 10; omega
    have h' := Real.log_le_log (by positivity : (0:ℝ) < ↑(t^10+t:ℕ)) (by exact_mod_cast h : (↑(t^10+t:ℕ):ℝ) ≤ (t:ℝ)^11)
    rw [Real.log_pow] at h'
    norm_num at h' ⊢
    linarith [Real.log_le_sub_one_of_pos tpos]
  have l2 : 1 ≤ Real.log (↑(t^10:ℕ)) := by
    have z := Real.log_le_sub_one_of_pos (inv_pos.mpr tpos)
    rw [Real.log_inv] at z
    have r : (t:ℝ)⁻¹ ≤ (4:ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) t4
    rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith
  have err : 2*(t:ℝ)^2 * Real.log (↑(t^10+t:ℕ)) ^ 2 ≤ (↑(t^10:ℕ):ℝ) * Real.log (↑(t^10:ℕ)) := by
    calc
      _ ≤ 2*(t:ℝ)^2 * (11*t)^2 := by gcongr
      _ = 242 * (t:ℝ)^4 := by ring
      _ ≤ (t:ℝ)^6 * (t:ℝ)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (242:ℝ) ≤ 4^6) (by gcongr)
      _ = (↑(t^10:ℕ):ℝ) := by push_cast; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) l2
  linarith

theorem flip_region (t : ℕ) (p q : ℕ) (hp : p ∈ primeBlock (t^4) (2*t^4))
    (hq : q ∈ primeBlock (t^8) (2*t^8)) : t^2*t^10 < p*q := by
  rw [show t^2*t^10=t^4*t^8 by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).1 (mem_Ioc.mp (mem_filter.mp hq).1).1
end
end TrianglePrimitive
#print axioms TrianglePrimitive.flip_family
#print axioms TrianglePrimitive.flip_region

