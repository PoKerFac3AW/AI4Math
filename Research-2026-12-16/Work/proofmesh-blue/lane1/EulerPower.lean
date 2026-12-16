import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic

theorem blue856_euler_power : ∀ a : ℝ, 0 ≤ a → ∀ X : Finset ℕ, (∀ p ∈ X, Nat.Prime p) →
  (∏ p ∈ X, (1+a*(p:ℝ)⁻¹)) ≤ Real.exp (2*a) * (∏ p ∈ X, (1+(p:ℝ)⁻¹))^a := by
  classical
  have sqbound : ∀ N : ℕ, (∑ a ∈ Finset.Icc 1 N, ((a:ℝ)^2)⁻¹) ≤ 2 := by
    intro N
    have H : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n, ((a:ℝ)^2)⁻¹) ≤ 2 - (n:ℝ)⁻¹ := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [he, Finset.sum_insert (by simp)]
        by_cases h : n = 0
        · subst n
          norm_num
        have hp : (0:ℝ) < (n:ℝ) := by positivity
        have hh : (((n:ℝ)+1)^2)⁻¹ ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact (H N).trans (sub_le_self _ (by positivity))
  intro a ha X hx
  have hA : 0 < ∏ p ∈ X, (1+a*(p:ℝ)⁻¹) := Finset.prod_pos (fun p _ => by positivity)
  have hB : 0 < ∏ p ∈ X, (1+(p:ℝ)⁻¹) := Finset.prod_pos (fun p _ => by positivity)
  rw [← Real.log_le_log_iff hA (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow hB, Real.log_prod (by intros; positivity), Real.log_prod (by intros; positivity)]
  have hsq : (∑ p ∈ X, ((p:ℝ)^2)⁻¹) ≤ 2 := by
    refine le_trans ?_ (sqbound (X.sup id))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hx p hp).one_le, Finset.le_sup (f := id) hp⟩
  have hterm (p : ℕ) : Real.log (1+a*(p:ℝ)⁻¹) ≤
      a*((p:ℝ)^2)⁻¹ + a*Real.log (1+(p:ℝ)⁻¹) := by
    let t : ℝ := (p:ℝ)⁻¹
    have ht : 0 ≤ t := by unfold t; positivity
    have h : t - t^2 ≤ 1 - (1+t)⁻¹ := by
      field_simp
      nlinarith [show 0 ≤ t^3 by positivity]
    have hg := h.trans (Real.one_sub_inv_le_log_of_pos (by positivity))
    have hg' := mul_le_mul_of_nonneg_left hg ha
    rw [← inv_pow]
    change Real.log (1+a*t) ≤ a*t^2 + a*Real.log (1+t)
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+a*t by positivity)]
  refine (Finset.sum_le_sum (s := X) (fun p _ => hterm p)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm 2]
  exact add_le_add (mul_le_mul_of_nonneg_left hsq ha) le_rfl
#print axioms blue856_euler_power
