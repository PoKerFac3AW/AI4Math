import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BlueFactorSelector
open Finset
def sign (b : Bool) : ℤ := if b then 1 else -1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor (M S : Finset ι) :
    (∑ x : ι → Bool, (∏ i, if i ∈ M then 1 + sign (x i) else 1) *
        (∏ i, if i ∈ S then sign (x i) else 1)) =
      if S ⊆ M then (2 : ℤ) ^ Fintype.card ι else 0 := by
  let F (i : ι) (b : Bool) : ℤ :=
    (if i ∈ M then 1 + sign b else 1) * (if i ∈ S then sign b else 1)
  have aux (i : ι) : (∑ b, F i b) = if i ∈ S ∧ i ∉ M then 0 else 2 := by
    by_cases hm : i ∈ M <;> by_cases hs : i ∈ S <;>
      simp [F, sign, hm, hs]
  calc
    _ = ∏ i, ∑ b, F i b := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun x _ => (prod_mul_distrib).symm
    _ = _ := by
      by_cases h : S ⊆ M
      · rw [ite_eq_left h]
        have h2 (i : ι) : ∑ b, F i b = 2 :=
          (aux i).trans (ite_eq_right (fun hi => hi.2 (h hi.1)))
        simp only [h2, prod_const, card_univ]
      · rw [ite_eq_right h]
        obtain ⟨i, hi, hn⟩ := not_subset.mp h
        exact prod_eq_zero (mem_univ i) ((aux i).trans (ite_eq_left ⟨hi, hn⟩))

#print axioms tensor
end BlueFactorSelector

