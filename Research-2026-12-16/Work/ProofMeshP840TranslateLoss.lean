import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PM840

def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2)

def loss (A : Finset ℕ) : ℕ :=
  (pairs A).card - ((pairs A).image (fun p => p.1 + p.2)).card

private theorem removable_card_le_loss {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S R : Finset α) (f : α → β) (hR : R ⊆ S)
    (hImage : S.image f = (S \ R).image f) :
    R.card ≤ S.card - (S.image f).card := by
  have h := Finset.card_image_le (s := S \ R) (f := f)
  rw [Finset.card_sdiff_of_subset hR] at h
  have hcard := Finset.card_le_card hR
  rw [hImage]
  omega

/-- Two disjoint, separated translates force one repeated sum per strict
pair of base elements, even when the base set has additional collisions. -/
theorem separatedTranslates_loss (B : Finset ℕ) (m t : ℕ)
    (hB : B ⊆ Finset.Icc 1 m) (ht : m < t) :
    B.card.choose 2 ≤ loss (B ∪ B.image (fun b => b + t)) := by
  classical
  let A := B ∪ B.image (fun b => b + t)
  let R := (pairs B).image (fun p => (p.1, p.2 + t))
  have hLow {b : ℕ} (hb : b ∈ B) : 1 ≤ b ∧ b ≤ m :=
    Finset.mem_Icc.mp (hB hb)
  have hInA {b : ℕ} (hb : b ∈ B) : b ∈ A := Finset.mem_union_left _ hb
  have hShift {b : ℕ} (hb : b ∈ B) : b + t ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  have hR : R ⊆ pairs A := by
    intro p hp
    obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hbc, hlt⟩ := Finset.mem_filter.mp hbc
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hInA hb, hShift hc⟩, by dsimp; omega⟩
  have hRcard : R.card = B.card.choose 2 := by
    dsimp [R]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_product_filter_lt
    · intro p q hpq
      have h₁ := congrArg Prod.fst hpq
      have h₂ := congrArg Prod.snd hpq
      apply Prod.ext
      · exact h₁
      · dsimp at h₂
        omega
  have hImage : (pairs A).image (fun p => p.1 + p.2) =
      ((pairs A) \ R).image (fun p => p.1 + p.2) := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      by_cases hpR : p ∈ R
      · obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hpR
        obtain ⟨hbc, hlt⟩ := Finset.mem_filter.mp hbc
        obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
        have hq : (c, b + t) ∈ pairs A := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_product.mpr ⟨hInA hc, hShift hb⟩, ?_⟩
          dsimp
          have := hLow hc
          omega
        have hqR : (c, b + t) ∉ R := by
          intro hqR
          obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hqR
          have huvlt := (Finset.mem_filter.mp huv).2
          have h₁ := congrArg Prod.fst heq
          have h₂ := congrArg Prod.snd heq
          dsimp at h₁ h₂ huvlt hlt
          omega
        exact Finset.mem_image.mpr
          ⟨(c, b + t), Finset.mem_sdiff.mpr ⟨hq, hqR⟩, by dsimp; omega⟩
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpR⟩, rfl⟩
    · exact Finset.image_subset_image Finset.sdiff_subset
  have h := removable_card_le_loss (pairs A) R (fun p => p.1 + p.2) hR hImage
  rwa [hRcard] at h

/-- The repeated sums quantitatively limit the size of this construction. -/
theorem separatedTranslates_card (B : Finset ℕ) (m t : ℕ)
    (hB : B ⊆ Finset.Icc 1 m) (ht : m < t) :
    ((B ∪ B.image (fun b => b + t)).card : ℝ) ≤
      2 + Real.sqrt (8 * (loss (B ∪ B.image (fun b => b + t)) : ℝ)) := by
  let A := B ∪ B.image (fun b => b + t)
  have hLoss : (B.card.choose 2 : ℝ) ≤ (loss A : ℝ) := by
    exact_mod_cast separatedTranslates_loss B m t hB ht
  rw [Nat.cast_choose_two] at hLoss
  have hUnion : A.card ≤ 2 * B.card := by
    have hu := Finset.card_union_le B (B.image (fun b => b + t))
    have him := Finset.card_image_le (s := B) (f := fun b => b + t)
    dsimp [A]
    omega
  have hUnionR : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hUnion
  have hroot := Real.sqrt_nonneg (8 * (loss A : ℝ))
  have hsq : (Real.sqrt (8 * (loss A : ℝ))) ^ 2 = 8 * (loss A : ℝ) :=
    Real.sq_sqrt (by positivity)
  by_cases hk : (B.card : ℝ) ≤ 1
  · dsimp [A] at hUnionR hroot
    linarith
  · have hpos : 0 ≤ 2 * (B.card : ℝ) - 2 := by linarith
    have hbound : (2 * (B.card : ℝ) - 2) ^ 2 ≤
        (Real.sqrt (8 * (loss A : ℝ))) ^ 2 := by nlinarith
    have hle := (sq_le_sq₀ hpos hroot).mp hbound
    change (A.card : ℝ) ≤ _
    linarith

/-- Sublinear loss forces sub-square-root size for separated equal translates. -/
theorem separatedTranslates_subsqrt (B : ℕ → Finset ℕ) (m t : ℕ → ℕ)
    (hB : ∀ n, B n ⊆ Finset.Icc 1 (m n)) (ht : ∀ n, m n < t n)
    (hLoss : Asymptotics.IsLittleO Filter.atTop
      (fun n => (loss (B n ∪ (B n).image (fun b => b + t n)) : ℝ))
      (fun n => (n : ℝ))) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n => ((B n ∪ (B n).image (fun b => b + t n)).card : ℝ))
      (fun n => Real.sqrt (n : ℝ)) := by
  have hn : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) ≤ n := Filter.Eventually.of_forall (by intro n; positivity)
  have hfour : Asymptotics.IsLittleO Filter.atTop (fun _ : ℕ => (4 : ℝ))
      (fun n => (n : ℝ)) := by
    apply Asymptotics.isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def, Real.norm_natCast] using
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  have htwo : Asymptotics.IsLittleO Filter.atTop (fun _ : ℕ => (2 : ℝ))
      (fun n => Real.sqrt (n : ℝ)) := by
    simpa using hfour.sqrt hn
  have hroot := (hLoss.const_mul_left 8).sqrt hn
  have hsum := htwo.add hroot
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [hsum.bound hc] with n hnBound
  have hcard := separatedTranslates_card (B n) (m n) (t n) (hB n) (ht n)
  have hnonneg : 0 ≤ 2 + Real.sqrt (8 * (loss (B n ∪ (B n).image (fun b => b + t n)) : ℝ)) :=
    by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤
    (B n ∪ (B n).image (fun b => b + t n)).card by positivity)]
  exact hcard.trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hnBound)

/-- The size and loss requirements of the frozen target exclude this entire
equal-translate construction, for every positive square-root coefficient. -/
theorem separatedTranslates_excludesCandidate (B : ℕ → Finset ℕ) (m t K : ℕ → ℕ)
    (q : ℝ) (hq : 0 < q)
    (hB : ∀ n, B n ⊆ Finset.Icc 1 (m n)) (ht : ∀ n, m n < t n)
    (hK : ∀ n, K n ≤ (B n ∪ (B n).image (fun b => b + t n)).card)
    (hEq : Asymptotics.IsEquivalent Filter.atTop (fun n => (K n : ℝ))
      (fun n => q * Real.sqrt (n : ℝ)))
    (hLoss : Asymptotics.IsLittleO Filter.atTop
      (fun n => (loss (B n ∪ (B n).image (fun b => b + t n)) : ℝ))
      (fun n => (n : ℝ))) : False := by
  have hsmall := separatedTranslates_subsqrt B m t hB ht hLoss
  have hsmallK : Asymptotics.IsLittleO Filter.atTop (fun n => (K n : ℝ))
      (fun n => Real.sqrt (n : ℝ)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hsmall.bound hc] with n hn
    have hle : (K n : ℝ) ≤ ((B n ∪ (B n).image (fun b => b + t n)).card : ℝ) :=
      by exact_mod_cast hK n
    simpa only [Real.norm_natCast] using hle.trans (by simpa only [Real.norm_natCast] using hn)
  have hqsmall := hEq.symm.trans_isLittleO hsmallK
  obtain ⟨n, hn, hN⟩ := ((hqsmall.bound (show 0 < q / 2 by linarith)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hn' : q * Real.sqrt (n : ℝ) ≤ (q / 2) * Real.sqrt (n : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (mul_pos hq hroot), abs_of_pos hroot] using hn
  nlinarith [mul_pos hq hroot]

end PM840

#print axioms PM840.separatedTranslates_loss
#print axioms PM840.separatedTranslates_card
#print axioms PM840.separatedTranslates_subsqrt
#print axioms PM840.separatedTranslates_excludesCandidate
