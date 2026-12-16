import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem blue856_subset_moment : ∀ X : Finset ℕ, (∀ p ∈ X, Nat.Prime p) →
  let D := fun S : Finset ℕ => ∏ p ∈ S, p
  (∑ S ∈ X.powerset, Real.log (D S : ℝ) * (D S : ℝ)⁻¹) ≤
   (∏ p ∈ X, (1+(p:ℝ)⁻¹)) * (∑ p ∈ X, Real.log (p:ℝ)/(p:ℝ)) := by
  intro X hX D
  induction X using Finset.induction_on with
  | empty => simp [D]
  | @insert p X hn ih =>
    have hp := hX p (Finset.mem_insert_self _ _)
    have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hx : ∀ q ∈ X, Nat.Prime q := fun q hq => hX q (Finset.mem_insert_of_mem hq)
    have mass : (∑ S ∈ X.powerset, (D S:ℝ)⁻¹) = ∏ q ∈ X, (1+(q:ℝ)⁻¹) := by
      rw [Finset.prod_one_add]
      simp only [D, Nat.cast_prod, Finset.prod_inv_distrib]
    have step (S : Finset ℕ) (hS : S ∈ X.powerset) :
        Real.log (D (insert p S):ℝ)*(D (insert p S):ℝ)⁻¹ =
          (p:ℝ)⁻¹*(Real.log (D S:ℝ)*(D S:ℝ)⁻¹) + (Real.log (p:ℝ)/p)*(D S:ℝ)⁻¹ := by
      have hpos : (0:ℝ) < D S := by
        exact_mod_cast (show (0:ℕ) < D S from Finset.prod_pos (fun q hq => (hx q (Finset.mem_powerset.mp hS hq)).pos))
      have he : D (insert p S) = p * D S := Finset.prod_insert (fun h => hn (Finset.mem_powerset.mp hS h))
      rw [he, Nat.cast_mul, Real.log_mul hpr.ne' hpos.ne', mul_inv_rev]
      ring
    rw [Finset.sum_powerset_insert hn, Finset.prod_insert hn, Finset.sum_insert hn]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
    have ha := ih hx
    have hb := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity)
    have hc : 0 ≤ (∏ q ∈ X, (1+(q:ℝ)⁻¹))*(Real.log (p:ℝ)/p)*(p:ℝ)⁻¹ := by positivity
    linarith only [ha,hb,hc]
#print axioms blue856_subset_moment
