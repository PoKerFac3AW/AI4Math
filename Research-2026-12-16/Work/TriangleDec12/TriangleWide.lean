import TriangleFlip
open Finset
namespace TrianglePrimitive
noncomputable section

theorem wide_family (t : ℕ) (ht : 4 ≤ t) (w : ℕ → ℝ) (hw : ∀ i < t^3, |w i| ≤ 1) :
    |localPair (t^8) (2*t^8) (t^16) (2*t^16) (t^20) (t^18) (t^18) (t^3) w| ≤
      (6 * Real.log 4 + 1) * (↑(t^20:ℕ):ℝ) * Real.log (↑(t^20:ℕ)) := by
  have ht0 : 0 < t := by omega
  have grow (k : ℕ) : 4*t^k ≤ t^(k+1) := by rw [pow_succ,mul_comm 4]; exact Nat.mul_le_mul_left _ ht
  have g1 : 4*t^1 ≤ t^2 := grow 1
  have g2 : 4*t^2 ≤ t^3 := grow 2
  have g3 : 4*t^3 ≤ t^4 := grow 3
  have g4 : 4*t^4 ≤ t^5 := grow 4
  have g5 : 4*t^5 ≤ t^6 := grow 5
  have g6 : 4*t^6 ≤ t^7 := grow 6
  have g7 : 4*t^7 ≤ t^8 := grow 7
  have g8 : 4*t^8 ≤ t^9 := grow 8
  have g9 : 4*t^9 ≤ t^10 := grow 9
  have g10 : 4*t^10 ≤ t^11 := grow 10
  have g11 : 4*t^11 ≤ t^12 := grow 11
  have g12 : 4*t^12 ≤ t^13 := grow 12
  have g13 : 4*t^13 ≤ t^14 := grow 13
  have g14 : 4*t^14 ≤ t^15 := grow 14
  have g15 : 4*t^15 ≤ t^16 := grow 15
  have g16 : 4*t^16 ≤ t^17 := grow 16
  have g17 : 4*t^17 ≤ t^18 := grow 17
  have g18 : 4*t^18 ≤ t^19 := grow 18
  have g19 : 4*t^19 ≤ t^20 := grow 19
  rw [pow_one] at g1
  let L := t^20 - (t^18+t^18+1)
  have hn : t^20=t^18+t^18+L+1 := by unfold L; omega
  have hc : L+t^18 < (t^16+1)^3 := by
    have hx : t^20 ≤ (t^16)^3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht0 (by decide)
    have hy : (t^16)^3 ≤ (t^16+1)^3 := by gcongr; omega
    omega
  have size : (t^18+min L (2*t^16)) * (t^18+(2*t^8)^2) * t^3 ≤ (t^20)^2 := by
    calc
      _ ≤ (2*t^18)*(2*t^18)*t^3 := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · omega
        · rw [show (2*t^8)^2=4*t^16 by ring]; omega
      _ = 4*t^39 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact grow 39
  have bound := switched_budget (t^8) (2*t^8) (t^16) (2*t^16) (t^20) (t^18) (t^18) L (t^3) w
    (by omega) (by omega) hn (by omega) (by omega) hw (by omega) (by omega) (by omega) le_rfl
    (by omega) le_rfl hc (by omega) size
  apply bound.trans
  have t4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have tpos : (0:ℝ) < t := by positivity
  have l0 : 0 ≤ Real.log (↑(t^20+t^3:ℕ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t^20+t^3 by omega))
  have l1 : Real.log (↑(t^20+t^3:ℕ)) ≤ 21*(t:ℝ) := by
    have h : t^20+t^3 ≤ t^21 := by have z : 4*t^20 ≤ t^21 := grow 20; omega
    have h' := Real.log_le_log (by positivity : (0:ℝ) < ↑(t^20+t^3:ℕ)) (by exact_mod_cast h : (↑(t^20+t^3:ℕ):ℝ) ≤ (t:ℝ)^21)
    rw [Real.log_pow] at h'
    norm_num at h' ⊢
    linarith [Real.log_le_sub_one_of_pos tpos]
  have l2 : 1 ≤ Real.log (↑(t^20:ℕ)) := by
    have z := Real.log_le_sub_one_of_pos (inv_pos.mpr tpos)
    rw [Real.log_inv] at z
    have r : (t:ℝ)⁻¹ ≤ (4:ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) t4
    rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith
  have err : 2*(↑(t^3:ℕ):ℝ)^2 * Real.log (↑(t^20+t^3:ℕ)) ^ 2 ≤ (↑(t^20:ℕ):ℝ) * Real.log (↑(t^20:ℕ)) := by
    calc
      _ ≤ 2*(↑(t^3:ℕ):ℝ)^2 * (21*t)^2 := by gcongr
      _ = 882 * (t:ℝ)^8 := by push_cast; ring
      _ ≤ (t:ℝ)^12 * (t:ℝ)^8 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (882:ℝ) ≤ 4^12) (by gcongr)
      _ = (↑(t^20:ℕ):ℝ) := by push_cast; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) l2
  linarith

theorem wide_region (t : ℕ) (p q : ℕ) (hp : p ∈ primeBlock (t^8) (2*t^8))
    (hq : q ∈ primeBlock (t^16) (2*t^16)) : t^4*t^20 < p*q := by
  rw [show t^4*t^20=t^8*t^16 by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).1 (mem_Ioc.mp (mem_filter.mp hq).1).1
theorem wide_gain (t : ℕ) (ht : 4 ≤ t) : t^18*t^3 = t*t^20 ∧ t^20 < t^18*t^3 := by
  have eq : t^18*t^3 = t*t^20 := by ring
  exact ⟨eq,by rw [eq]; exact lt_mul_of_one_lt_left (by positivity) (by omega)⟩
end
end TrianglePrimitive
#print axioms TrianglePrimitive.wide_family
#print axioms TrianglePrimitive.wide_region

