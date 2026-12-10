import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Basic

theorem Conjectures.TwinPrimes.FqQuadraticResidueCancellation : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
    (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1)) = 0) := by
  intro F _ _ _
  let nonzero : Finset F := Finset.univ.filter (fun b => b ≠ 0)
  have hsquares : (Finset.univ.filter (fun c : F => c ^ 2 ∈ nonzero)) = nonzero := by
    ext c
    simp [nonzero]
  have hcount :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ nonzero (fun c : F => c ^ 2)
  rw [hsquares] at hcount
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) hcount
  change (∑ b ∈ nonzero,
    (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum, hcast]
  simp

#print axioms Conjectures.TwinPrimes.FqQuadraticResidueCancellation
