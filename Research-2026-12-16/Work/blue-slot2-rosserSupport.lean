import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem signedSupport : ∀ (P M : Finset ℕ) (Z : ℝ), 0 ≤ Z → Disjoint P M → P ∪ M ⊆ Finset.Icc 1 ⌊Z⌋₊ →
    let w (d : ℕ) : ℝ := if d ∈ P then 1 else -1
    (∀ d ∈ P ∪ M, 0 < d) ∧
    (∀ m : ℕ, (∑ d ∈ P ∪ M, if d ∣ m then w d else 0) =
      ((P.filter (fun d => d ∣ m)).card : ℝ) - ((M.filter (fun d => d ∣ m)).card : ℝ)) ∧
    ((∑ d ∈ P ∪ M, w d / (d:ℝ)) = (∑ d ∈ P, 1 / (d:ℝ)) - ∑ d ∈ M, 1 / (d:ℝ)) ∧
    (∑ d ∈ P ∪ M, |w d|) ≤ Z := by
  intro P M Z hZ hd hsub w
  have wp : ∀ d ∈ P, w d = 1 := fun d h => ite_eq_left h
  have wm : ∀ d ∈ M, w d = -1 := fun d h => ite_eq_right (fun hp => Finset.disjoint_left.mp hd hp h)
  have applyw (g : ℕ → ℝ) : (∑ d ∈ P ∪ M, w d * g d) = (∑ d ∈ P, g d) - ∑ d ∈ M, g d := by
    rw [Finset.sum_union hd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun d h => by rw [wp d h, one_mul]
    · exact Finset.sum_congr rfl fun d h => by rw [wm d h, neg_one_mul]
  refine ⟨fun d h => (Finset.mem_Icc.mp (hsub h)).1, ?_, ?_, ?_⟩
  · intro m
    have h := applyw (fun d => if d ∣ m then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    rw [← Finset.sum_filter]
    exact h
  · simpa only [div_eq_mul_inv, one_mul] using applyw (fun d => 1 / (d:ℝ))
  · have h := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    calc
      _ = ∑ _d ∈ P ∪ M, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        dsimp [w]
        split <;> norm_num
      _ = ((P ∪ M).card:ℝ) := by simp
      _ ≤ _ := (Nat.cast_le.mpr h).trans (Nat.floor_le hZ)
#print axioms signedSupport
theorem glue (richert_rosser_least_prime_toggle : ∀ (n : ℕ) (P M : Finset ℕ), 1 ∈ P → (∀ d ∈ M, 2 ≤ d ∧ d.minFac ^ 4 < n) → (∀ d ∈ P, 0 < d ∧ (d = 1 ∨ d.minFac ^ 4 < n)) →
    (∀ d ∈ P, ∀ r : ℕ, r.Prime → r ^ 4 < n → (d = 1 ∨ r ≤ d.minFac) →
      (if r ∣ d then d/r ∈ M ∧ ¬ r ∣ d/r else d*r ∈ M)) →
    ∀ m : ℕ, 2 ≤ m →
    let v := ((P.filter (fun d => d ∣ m)).card : ℝ) - ((M.filter (fun d => d ∣ m)).card : ℝ)
    if n ≤ m.minFac ^ 4 then v = 1 else v ≤ 0)
    (richert_rosser_signed_support : ∀ (P M : Finset ℕ) (Z : ℝ), 0 ≤ Z → Disjoint P M → P ∪ M ⊆ Finset.Icc 1 ⌊Z⌋₊ →
    let w (d : ℕ) : ℝ := if d ∈ P then 1 else -1
    (∀ d ∈ P ∪ M, 0 < d) ∧
    (∀ m : ℕ, (∑ d ∈ P ∪ M, if d ∣ m then w d else 0) =
      ((P.filter (fun d => d ∣ m)).card : ℝ) - ((M.filter (fun d => d ∣ m)).card : ℝ)) ∧
    ((∑ d ∈ P ∪ M, w d / (d:ℝ)) = (∑ d ∈ P, 1 / (d:ℝ)) - ∑ d ∈ M, 1 / (d:ℝ)) ∧
    (∑ d ∈ P ∪ M, |w d|) ≤ Z)
    (richert_rosser_reciprocal_mass : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∃ P M : Finset ℕ,
    Disjoint P M ∧ P ∪ M ⊆ Finset.Icc 1 ⌊(1/16:ℝ) * (n:ℝ) / Real.log (n:ℝ)⌋₊ ∧
    1 ∈ P ∧ (∀ d ∈ M, 2 ≤ d ∧ d.minFac ^ 4 < n) ∧ (∀ d ∈ P, 0 < d ∧ (d = 1 ∨ d.minFac ^ 4 < n)) ∧
    (∀ d ∈ P, ∀ r : ℕ, r.Prime → r ^ 4 < n → (d = 1 ∨ r ≤ d.minFac) →
      (if r ∣ d then d/r ∈ M ∧ ¬ r ∣ d/r else d*r ∈ M)) ∧
    (69/32:ℝ) / Real.log (n:ℝ) ≤ (∑ d ∈ P, 1 / (d:ℝ)) - ∑ d ∈ M, 1 / (d:ℝ)) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∃ (D : Finset ℕ) (w : ℕ → ℝ),
    ((∀ d ∈ D, 0 < d) ∧
    (∀ m : ℕ, 2 ≤ m → (∑ d ∈ D, if d ∣ m then w d else 0) ≤
      if n ≤ m.minFac ^ 4 then (1:ℝ) else 0)) ∧
    (69/32:ℝ) / Real.log (n:ℝ) ≤ (∑ d ∈ D, w d / (d:ℝ)) ∧
    (∑ d ∈ D, |w d|) ≤ (1/16:ℝ) * (n:ℝ) / Real.log (n:ℝ) := by
  obtain ⟨N, hN, h⟩ := richert_rosser_reciprocal_mass
  refine ⟨N, hN, ?_⟩
  intro n hn
  obtain ⟨P,M,hd,hs,h1,hm,hp,ht,hmain⟩ := h n hn
  have hl := Real.log_natCast_nonneg n
  obtain ⟨hpos, hdiv, hinv, habs⟩ := richert_rosser_signed_support P M _
    (by positivity) hd hs
  refine ⟨P ∪ M, fun d => if d ∈ P then 1 else -1, ⟨hpos, ?_⟩, hinv.symm ▸ hmain, habs⟩
  intro m hm2
  rw [hdiv m]
  have vv := richert_rosser_least_prime_toggle n P M h1 hm hp ht m hm2
  dsimp only at vv
  split <;> rename_i hh
  · exact ((ite_eq_left hh).mp vv).le
  · exact (ite_eq_right hh).mp vv
#print axioms glue
