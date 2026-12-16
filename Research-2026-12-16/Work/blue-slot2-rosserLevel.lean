import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem betaLevel : ∀ (n D : ℕ) (G : ℕ → ℕ → Prop),
    (∀ d, G 0 d ↔ d = 1) → (∀ j d, G (j+1) d ↔ 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ G j (d/d.minFac)) →
    1 ≤ D → (∀ r : ℕ, r^4 < n → r ≤ D) →
    ∀ j d, G j d → (1 ≤ d ∧ d ≤ D) ∧ (∀ k, G k d → j = k) := by
  intro n D G hz hs hd hr j
  induction j with
  | zero =>
    intro d h
    have he := (hz d).mp h
    refine ⟨by omega, ?_⟩
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have := ((hs k d).mp hk).1
      omega
  | succ j ih =>
    intro d h
    obtain ⟨hd2, hp, horder, hlevel, hprev⟩ := (hs j d).mp h
    obtain ⟨hb, hu⟩ := ih _ hprev
    have he : d / d.minFac * d.minFac = d := Nat.div_mul_cancel (Nat.minFac_dvd d)
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · by_cases hj : Even (j+1)
      · have h2 := (Nat.minFac_prime (show d ≠ 1 by omega)).two_le
        exact (Nat.le_mul_of_pos_right d (by positivity : 0 < d.minFac ^ 2)).trans (hlevel hj).le
      · rcases horder with h1|hlt
        · rw [h1,one_mul] at he
          exact he ▸ hr d.minFac hp
        · cases j with
          | zero =>
            have h1 := (hz _).mp hprev
            rw [h1] at hlt
            simp at hlt
            have := (Nat.minFac_prime (show d ≠ 1 by omega)).two_le
            omega
          | succ i =>
            have hi : Even (i+1) := by simpa only [Nat.even_add_one, not_not] using hj
            have hD := ((hs i _).mp hprev).2.2.2.1 hi
            have hle : d.minFac ≤ (d/d.minFac).minFac ^ 2 :=
              hlt.le.trans (Nat.le_self_pow (by decide) _)
            exact he ▸ (Nat.mul_le_mul_left (d/d.minFac) hle).trans hD.le
    · intro k hk
      cases k with
      | zero =>
        have := (hz d).mp hk
        omega
      | succ i =>
        exact congrArg Nat.succ (hu i ((hs i d).mp hk).2.2.2.2)
#print axioms betaLevel
#check Nat.odd_add_one
#check Nat.even_add_one
#check Nat.not_even_iff_odd
#check Nat.minFac_le_of_dvd
#check Nat.minFac_prime
#check Nat.prime_dvd_prime_iff_eq
#check Nat.mul_div_cancel
