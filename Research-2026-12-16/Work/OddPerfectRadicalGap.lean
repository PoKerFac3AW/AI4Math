import Mathlib

open Finset

namespace OddPerfectRadical

private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (mem_insert_of_mem hj)
    have hprod : 0 ≤ ∏ j ∈ s, (1 - f j) :=
      prod_nonneg (fun j hj => sub_nonneg.mpr (hs j hj).2)
    have hprod1 : ∏ j ∈ s, (1 - f j) ≤ 1 := by
      simpa using prod_le_prod (fun j hj => sub_nonneg.mpr (hs j hj).2)
        (fun j hj => sub_le_self 1 (hs j hj).1)
    rw [prod_insert hi, sum_insert hi]
    have hmul := mul_le_mul_of_nonneg_left hprod1 (hf i (mem_insert_self ..)).1
    linarith only [ih hs, hmul]

/-- If all components exceed the conjectural cutoff, testing the proper
divisor obtained by lowering one exponent forces a small integer gap. -/
theorem radical_gap_of_large_components {ι : Type*} (s : Finset ι) (j : ι)
    (hj : j ∈ s) (R D : ℝ) (hR : 1 ≤ R) (hD : 0 < D)
    (p a : ι → ℝ) (hp : 1 ≤ p j)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 / (2 * R))
    (hja : p j * a j ≤ 1)
    (hs : (R / D) * (∏ i ∈ s, (1 - if i = j then p j * a i else a i)) < 2) :
    R - 2 * D < ((s.card : ℝ) + p j - 1) / 2 := by
  classical
  let f : ι → ℝ := fun i => if i = j then p j * a i else a i
  have hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i hi
    by_cases he : i = j
    · subst i
      simpa [f] using And.intro (mul_nonneg (zero_le_one.trans hp) (ha j hj).1) hja
    · have hcut : (1 : ℝ) / (2 * R) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hle := (ha i hi).2.trans hcut
      simpa [f, he] using And.intro (ha i hi).1 hle
  have htail := one_sub_prod_le_sum s f hf
  have hmass : R - 2 * D < R * (1 - ∏ i ∈ s, (1 - f i)) := by
    change (R / D) * (∏ i ∈ s, (1 - f i)) < 2 at hs
    rw [div_mul_eq_mul_div] at hs
    have hh := (div_lt_iff₀ hD).mp hs
    linarith only [hh]
  have hcount : (∑ i ∈ s, f i) ≤ ((s.card : ℝ) + p j - 1) * (1 / (2 * R)) := by
    rw [← insert_erase hj, sum_insert (notMem_erase ..), card_insert_of_notMem (notMem_erase ..)]
    simp only [f, if_pos rfl, Nat.cast_add, Nat.cast_one]
    have hjbound := mul_le_mul_of_nonneg_left (ha j hj).2 (zero_le_one.trans hp)
    have ht : (∑ i ∈ s.erase j, (if i = j then p j * a i else a i)) ≤
        ∑ _i ∈ s.erase j, (1 / (2 * R)) := by
      apply sum_le_sum
      intro i hi
      rw [if_neg (mem_erase.mp hi).1]
      exact (ha i (mem_erase.mp hi).2).2
    rw [sum_const, nsmul_eq_mul] at ht
    exact (add_le_add hjbound ht).trans_eq (by ring)
  calc
    _ < R * (1 - ∏ i ∈ s, (1 - f i)) := hmass
    _ ≤ R * (∑ i ∈ s, f i) := mul_le_mul_of_nonneg_left htail (by linarith)
    _ ≤ R * (((s.card : ℝ) + p j - 1) * (1 / (2 * R))) :=
      mul_le_mul_of_nonneg_left hcount (by linarith)
    _ = _ := by field_simp <;> ring

#print axioms radical_gap_of_large_components

end OddPerfectRadical
