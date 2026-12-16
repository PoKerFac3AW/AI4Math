import Mathlib

namespace Blue854

theorem reserve_fits (g : ℕ) (R T : Finset ℕ)
    (hp : ∀ p ∈ R, p.Prime ∧ g < p*p)
    (hx : ∀ x ∈ T, 0 < x ∧ x < g)
    (hcard : T.card + 2 ≤ R.card) :
    ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card := by
  classical
  intro S hS
  let D := T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))
  change D.card + S.card ≤ R.card
  by_cases h : S.card ≤ 2
  · have hd : D.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  by_contra hn
  have hc : S.card ≤ R.card := Finset.card_le_card hS
  have hne : D.card ≠ 0 := by omega
  obtain ⟨x, hxD⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨hxT, hxDiv⟩ := Finset.mem_filter.mp hxD
  have hOne (n : ℕ) (hn0 : 0 < n) (hng : n ≤ g) :
      (S.filter (fun p => p ∣ n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpn q hqn
    obtain ⟨hps, hpnd⟩ := Finset.mem_filter.mp hpn
    obtain ⟨hqs, hqnd⟩ := Finset.mem_filter.mp hqn
    obtain ⟨pp, hpp⟩ := hp p (hS hps)
    obtain ⟨pq, hqq⟩ := hp q (hS hqs)
    by_contra hneq
    have hc' : p.Coprime q := by
      exact (pp.coprime_iff_not_dvd).2 (fun hd => hneq ((Nat.dvd_prime pq).mp hd |>.resolve_left pp.ne_one))
    have hprod := Nat.le_of_dvd hn0 (hc'.mul_dvd_of_dvd_of_dvd hpnd hqnd)
    rcases le_total p q with hlt | hlt
    · have := Nat.mul_le_mul_left p hlt
      omega
    · have := Nat.mul_le_mul_right q hlt
      omega
  have hsub : S ⊆ (S.filter (fun p => p ∣ x)) ∪ (S.filter (fun p => p ∣ g-x)) := by
    intro p hps
    rcases (hp p (hS hps)).1.dvd_mul.mp (hxDiv p hps) with hdiv | hdiv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hps,hdiv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hps,hdiv⟩)
  have h1 := hOne x (hx x hxT).1 (hx x hxT).2.le
  have h2 := hOne (g-x) (by have := (hx x hxT).2; omega) (by omega)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

#print axioms reserve_fits
end Blue854
