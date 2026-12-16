import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

theorem Conjectures.Tfc.MassEnergyScale : (by
    classical
    exact ∀ a b β : ℝ, 0 < a → 0 < b → 0 < β → β < 1 → let y := (b * β / a) ^ ((1 - β)⁻¹); 0 < y ∧ ∀ z : ℝ, 0 < z → z ≠ y → a*y - b*y^β < a*z - b*z^β) := by
  intro a b β ha hb hβ0 hβ1
  dsimp only
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hbase : 0 < b * β / a := by positivity
  set y : ℝ := (b * β / a) ^ (1 - β)⁻¹
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hbase _
  refine ⟨hy_pos, ?_⟩
  intro z hz hzy
  have hy_pow : y ^ (1 - β) = b * β / a := by
    rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ h1β.ne', Real.rpow_one]
  have hay : a * y = b * β * y ^ β := by
    have h1 : y = y ^ (1 - β) * y ^ β := by
      rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
    have h2 : a * y ^ (1 - β) = b * β := by
      rw [hy_pow, mul_div_cancel₀ _ ha.ne']
    calc a * y = a * (y ^ (1 - β) * y ^ β) := by rw [← h1]
      _ = (a * y ^ (1 - β)) * y ^ β := by ring
      _ = b * β * y ^ β := by rw [h2]
  set t : ℝ := z / y
  have ht_pos : 0 < t := div_pos hz hy_pos
  have ht_ne : t ≠ 1 := by
    intro h
    apply hzy
    exact (div_eq_one_iff_eq hy_pos.ne').mp h
  have hlog_lt : β * Real.log t < Real.log (β * t + (1 - β)) := by
    have hsc := strictConcaveOn_log_Ioi
    have h := hsc.2 (Set.mem_Ioi.mpr ht_pos) (Set.mem_Ioi.mpr one_pos) ht_ne hβ0 h1β (by ring : β + (1 - β) = 1)
    simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at h
    exact h
  have hrpow_lt : t ^ β < β * t + (1 - β) := by
    have hpos_rhs : 0 < β * t + (1 - β) := by positivity
    rw [Real.rpow_def_of_pos ht_pos, mul_comm (Real.log t) β]
    calc Real.exp (β * Real.log t) < Real.exp (Real.log (β * t + (1 - β))) := Real.exp_lt_exp.mpr hlog_lt
      _ = β * t + (1 - β) := Real.exp_log hpos_rhs
  have hz_eq : z = t * y := (div_mul_cancel₀ z hy_pos.ne').symm
  have hz_pow : z ^ β = t ^ β * y ^ β := by
    rw [hz_eq, Real.mul_rpow ht_pos.le hy_pos.le]
  have hby_pos : 0 < b * y ^ β := mul_pos hb (Real.rpow_pos_of_pos hy_pos β)
  have hdiff : (a * z - b * z ^ β) - (a * y - b * y ^ β) =
      b * y ^ β * (β * t + (1 - β) - t ^ β) := by
    rw [hz_pow, hz_eq]
    have h3 : a * (t * y) = t * (a * y) := by ring
    rw [h3, hay]
    ring
  have hpos_diff : 0 < (a * z - b * z ^ β) - (a * y - b * y ^ β) := by
    rw [hdiff]
    exact mul_pos hby_pos (sub_pos.mpr hrpow_lt)
  linarith
