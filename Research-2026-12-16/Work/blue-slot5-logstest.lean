import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

example : True := by
  have logs : ∀ n : ℕ, 2 ≤ n →
      let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
      0 < Real.log (n:ℝ) ∧ 0 < Real.log y ∧
      0 ≤ 1 / Real.log (n:ℝ) - 1 / Real.log y ∧
      (2 * (n:ℝ)) * (2 * Real.log y) * (1 / Real.log (n:ℝ) - 1 / Real.log y) ≤
        4 / Real.log (n:ℝ) := by
    intro n hn y
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm : 0 < y := by unfold y; positivity
    have hb : 1 < (n:ℝ) := by exact_mod_cast hn
    have hs : y ≤ (n:ℝ)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      push_cast
      nlinarith
    have hny : (n:ℝ) ≤ y := by
      apply Real.le_sqrt_of_sq_le
      push_cast
      nlinarith
    have hln := Real.log_pos hb
    have hly := Real.log_pos (hb.trans_le hny)
    refine ⟨hln,hly,sub_nonneg.mpr (one_div_le_one_div_of_le hln (Real.log_le_log hp hny)),?_⟩
    have he : Real.log y - Real.log (n:ℝ) ≤ 1/(n:ℝ) := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hm hp)).trans ?_
      rw [sub_le_iff_le_add]
      field_simp
      linarith
    have he' := (le_div_iff₀ hp).mp he
    field_simp
    linarith only [he']
  trivial