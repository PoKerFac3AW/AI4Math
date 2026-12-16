import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
theorem betaStep : ∀ (n D : ℕ) (G : ℕ → ℕ → Prop),
    (∀ d, G 0 d ↔ d = 1) → (∀ j d, G (j+1) d ↔ 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ G j (d/d.minFac)) →
    ∀ j d, Even j → G j d → ∀ r : ℕ, r.Prime → r^4 < n → (d = 1 ∨ r ≤ d.minFac) →
      if r ∣ d then (∃ i, Odd i ∧ G i (d/r)) ∧ ¬ r ∣ d/r else ∃ i, Odd i ∧ G i (d*r) := by
  intro n D G hz hs j d hj hg r hr hsmall hmin
  split
  · rename_i hd
    have hd1 : d ≠ 1 := by
      intro h
      exact hr.not_dvd_one (h ▸ hd)
    have he := le_antisymm (hmin.resolve_left hd1) (Nat.minFac_le_of_dvd hr.two_le hd)
    cases j with
    | zero => exact (hd1 ((hz d).mp hg)).elim
    | succ j =>
      obtain ⟨_,_,horder,_,hprev⟩ := (hs j d).mp hg
      rw [← he] at hprev horder
      refine ⟨⟨j,Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hj),hprev⟩, ?_⟩
      intro h
      rcases horder with h1|hlt
      · exact hr.not_dvd_one (h1 ▸ h)
      · exact (not_lt_of_ge (Nat.minFac_le_of_dvd hr.two_le h)) hlt
  · rename_i hd
    have horder : d = 1 ∨ r < d.minFac := by
      rcases hmin with h1|hle
      · exact Or.inl h1
      · exact Or.inr (lt_of_le_of_ne hle fun e => hd (e.symm ▸ Nat.minFac_dvd d))
    have hpos : 0 < d := Nat.pos_of_ne_zero fun e => hd (e ▸ dvd_zero r)
    have hd2 : 2 ≤ d*r := hr.two_le.trans (Nat.le_mul_of_pos_left _ hpos)
    have hp := Nat.minFac_prime (show d*r ≠ 1 by omega)
    have he : (d*r).minFac = r := by
      apply le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left r d))
      rcases hp.dvd_mul.mp (Nat.minFac_dvd (d*r)) with h|h
      · rcases horder with h1|hlt
        · exact (hp.not_dvd_one (h1 ▸ h)).elim
        · exact hlt.le.trans (Nat.minFac_le_of_dvd hp.two_le h)
      · exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).ge
    refine ⟨j+1,Nat.not_even_iff_odd.mp (by rw [Nat.even_add_one]; exact not_not.mpr hj),?_⟩
    rw [hs, he, Nat.mul_div_cancel _ hr.pos]
    exact ⟨hd2,hsmall,horder,fun h => (Nat.even_add_one.mp h hj).elim,hg⟩
#print axioms betaStep
theorem rosserGap : (69/32:ℝ) + 1/25 < 2 * Real.log 3 := by linarith [Real.log_three_gt_d9]
#print axioms rosserGap
