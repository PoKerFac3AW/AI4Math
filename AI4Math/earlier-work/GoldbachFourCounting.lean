import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace GoldbachFourCounting

def PairSum (n : ℕ) : Prop :=
  ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n

private theorem reflection_overlap (n : ℕ) (base left right : Finset ℕ)
    (hleft : left ⊆ base) (hright : ∀ b ∈ right, b ≤ n)
    (hreflect : ∀ b ∈ right, n - b ∈ base)
    (hcard : base.card < left.card + right.card) :
    ∃ a ∈ left, ∃ b ∈ right, a + b = n := by
  classical
  let reflected := right.image (fun b => n - b)
  have hreflected : reflected.card = right.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    change n - a = n - b at hab
    have ha' := hright a ha
    have hb' := hright b hb
    omega
  by_contra hnone
  have hdisjoint : Disjoint left reflected := by
    apply Finset.disjoint_left.mpr
    intro a ha hmem
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
    have hb' := hright b hb
    exact hnone ⟨n - b, ha, b, hb, by omega⟩
  have hunion : left ∪ reflected ⊆ base := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hleft ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hreflect b hb
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisjoint, hreflected] at hle
  omega

theorem even_of_majority (n : ℕ) (hn : Even n) :
    let base := (Finset.range (n + 1)).filter Even
    let good := @Finset.filter ℕ PairSum (Classical.decPred _) base
    base.card < good.card + good.card →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  classical
  dsimp only
  intro hcard
  let base := (Finset.range (n + 1)).filter Even
  let good := @Finset.filter ℕ PairSum (Classical.decPred _) base
  have hsub : good ⊆ base := Finset.filter_subset _ _
  have hmem (a : ℕ) (ha : a ∈ good) : a ≤ n ∧ Even a := by
    simpa [base, Nat.lt_succ_iff] using hsub ha
  have hreflect (a : ℕ) (ha : a ∈ good) : n - a ∈ base := by
    have ⟨hale, hae⟩ := hmem a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hae
    exact ⟨u - v, by omega⟩
  obtain ⟨a, ha, b, hb, hab⟩ :=
    reflection_overlap n base good good hsub (fun a ha => (hmem a ha).1) hreflect hcard
  obtain ⟨p, q, hp, hq, hpq⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨r, s, hr, hs, hrs⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨[p, q, r, s], by simp, by simp [hp, hq, hr, hs], ?_⟩
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem odd_of_prime_count (n : ℕ) (hn : Odd n) :
    let base := (Finset.range (n + 1)).filter Even
    let good := @Finset.filter ℕ PairSum (Classical.decPred _) base
    let primes := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)
    base.card < good.card + primes.card →
    ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  classical
  dsimp only
  intro hcard
  let base := (Finset.range (n + 1)).filter Even
  let good := @Finset.filter ℕ PairSum (Classical.decPred _) base
  let primes := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)
  have hsub : good ⊆ base := Finset.filter_subset _ _
  have hmem (p : ℕ) (hp : p ∈ primes) : p ≤ n ∧ p.Prime ∧ Odd p := by
    simpa [primes, Nat.lt_succ_iff] using hp
  have hreflect (p : ℕ) (hp : p ∈ primes) : n - p ∈ base := by
    have ⟨hple, _, hpo⟩ := hmem p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hpo
    exact ⟨u - v, by omega⟩
  obtain ⟨a, ha, p, hp, hap⟩ :=
    reflection_overlap n base good primes hsub (fun p hp => (hmem p hp).1) hreflect hcard
  obtain ⟨q, r, hq, hr, hqr⟩ := (Finset.mem_filter.mp ha).2
  have hp' := (hmem p hp).2.1
  refine ⟨[q, r, p], by simp, by simp [hq, hr, hp'], ?_⟩
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

noncomputable def exceptionalEven (n : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter Even).filter (fun m => ¬ PairSum m)

theorem atMostFour_of_exception_bound (n : ℕ)
    (hEven : Even n → 2 * (exceptionalEven n).card <
      ((Finset.range (n + 1)).filter Even).card)
    (hOdd : Odd n → (exceptionalEven n).card <
      ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)).card) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  classical
  let base := (Finset.range (n + 1)).filter Even
  let good := @Finset.filter ℕ PairSum (Classical.decPred _) base
  have hc : good.card + (exceptionalEven n).card = base.card := by
    simpa [good, base, exceptionalEven] using
      (Finset.card_filter_add_card_filter_not (s := base) (p := PairSum))
  rcases Nat.even_or_odd n with hn | hn
  · have h := hEven hn
    change 2 * (exceptionalEven n).card < base.card at h
    exact even_of_majority n hn (show base.card < good.card + good.card by omega)
  · have h := hOdd hn
    obtain ⟨l, hl, hp, hsum⟩ := odd_of_prime_count n hn
      (show base.card < good.card +
        ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)).card by omega)
    exact ⟨l, by omega, hp, hsum⟩

theorem atMostFour_of_twice_exception_lt_odd_primes (n : ℕ)
    (hbound : 2 * (exceptionalEven n).card <
      ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)).card) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  classical
  apply atMostFour_of_exception_bound n
  · intro _
    let primes := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)
    let base := (Finset.range (n + 1)).filter Even
    have hcard : primes.card ≤ base.card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ => p - 1)
      · intro p hp
        change p - 1 ∈ base
        have ⟨hpRange, _, hpOdd⟩ := Finset.mem_filter.mp hp
        have hpLt := Finset.mem_range.mp hpRange
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        obtain ⟨u, hu⟩ := hpOdd
        exact ⟨u, by omega⟩
      · intro p hp q hq hpq
        have hpPos := (Finset.mem_filter.mp hp).2.1.pos
        have hqPos := (Finset.mem_filter.mp hq).2.1.pos
        change p - 1 = q - 1 at hpq
        omega
    exact hbound.trans_le hcard
  · intro _
    omega

end GoldbachFourCounting

#print axioms GoldbachFourCounting.even_of_majority
#print axioms GoldbachFourCounting.odd_of_prime_count
#print axioms GoldbachFourCounting.atMostFour_of_exception_bound
#print axioms GoldbachFourCounting.atMostFour_of_twice_exception_lt_odd_primes
