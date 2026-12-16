import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem rosserPair : ∀ (n : ℕ) (P M : Finset ℕ), 1 ∈ P → (∀ d ∈ M, 2 ≤ d ∧ d.minFac ^ 4 < n) → (∀ d ∈ P, 0 < d ∧ (d = 1 ∨ d.minFac ^ 4 < n)) →
    (∀ d ∈ P, ∀ r : ℕ, r.Prime → r ^ 4 < n → (d = 1 ∨ r ≤ d.minFac) →
      (if r ∣ d then d/r ∈ M ∧ ¬ r ∣ d/r else d*r ∈ M)) →
    ∀ m : ℕ, 2 ≤ m →
    let v := ((P.filter (fun d => d ∣ m)).card : ℝ) - ((M.filter (fun d => d ∣ m)).card : ℝ)
    if n ≤ m.minFac ^ 4 then v = 1 else v ≤ 0 := by
  intro n P M h1P hmM hp htoggle m hm v
  classical
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hrm : r ∣ m := Nat.minFac_dvd m
  let D := P.filter (fun d => d ∣ m)
  let E := M.filter (fun d => d ∣ m)
  have small (d : ℕ) (hd : d ∈ D) : d = 1 ∨ r ≤ d.minFac := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    by_cases h : d = 1
    · exact Or.inl h
    · exact Or.inr (Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
        ((Nat.minFac_dvd d).trans h2))
  split
  · rename_i good
    have sub : D ⊆ {1} := by
      intro d hd
      have h := (hp d (Finset.mem_filter.mp hd).1).2
      apply Finset.mem_singleton.mpr
      rcases small d hd with h1|hle
      · exact h1
      · exact h.resolve_right (not_lt_of_ge (good.trans (Nat.pow_le_pow_left hle _)))
    have dEq : D = {1} := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨h1P,one_dvd m⟩))
    have eEq : E = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd2,hbad⟩ := hmM d h1
      have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (show d ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd d).trans h2)
      exact (not_lt_of_ge (good.trans (Nat.pow_le_pow_left hle _))) hbad
    change (D.card:ℝ) - (E.card:ℝ) = 1
    simp [dEq,eEq]
  · rename_i bad
    have hbad : r^4 < n := Nat.lt_of_not_ge bad
    let f (d : ℕ) := if r ∣ d then d/r else d*r
    have pair (d : ℕ) (hd : d ∈ D) : f d ∈ E ∧ f (f d) = d := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
      have h := htoggle d h1 r hr hbad (small d hd)
      by_cases k : r ∣ d
      · rw [ite_eq_left k] at h
        have hfd : f d = d/r := ite_eq_left k
        rw [hfd]
        exact ⟨Finset.mem_filter.mpr ⟨h.1,(Nat.div_dvd_of_dvd k).trans h2⟩,
          (ite_eq_right h.2).trans (Nat.div_mul_cancel k)⟩
      · rw [ite_eq_right k] at h
        have hfd : f d = d*r := ite_eq_right k
        rw [hfd]
        have hc := (hr.coprime_iff_not_dvd.mpr k).symm
        exact ⟨Finset.mem_filter.mpr ⟨h,hc.mul_dvd_of_dvd_of_dvd h2 hrm⟩,
          (ite_eq_left (dvd_mul_left r d)).trans (Nat.mul_div_cancel _ hr.pos)⟩
    have hle : D.card ≤ E.card := by
      apply Finset.card_le_card_of_injOn f
      · exact fun d hd => (pair d hd).1
      · intro a ha b hb hab
        exact (pair a ha).2.symm.trans ((congrArg f hab).trans (pair b hb).2)
    exact sub_nonpos.mpr (Nat.cast_le.mpr hle)
#print axioms rosserPair
