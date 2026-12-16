import Mathlib
open Filter
namespace Blue854

noncomputable def Q (k : ℕ) := (Finset.range k).image (Nat.nth Nat.Prime)
def U (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ) :=
  (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
def efficient (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
def fits (g : ℕ) (R T : Finset ℕ) :=
  ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card
def anchored (k g : ℕ) :=
  4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
    (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧ fits g (Q k \ B) (U g B r)
theorem anchored_small (k g : ℕ) (hg : 4 ≤ g) (he : 2 ∣ g) (hb : 2 * g ≤ k) :
    anchored k g := by
  refine ⟨hg,he,∅,Finset.empty_subset _,fun _ => 0,by simp [efficient],by simp,?_⟩
  have hU : U g ∅ (fun _ => 0) = Finset.Ioo 0 g := by simp [U]
  rw [Finset.sdiff_empty, hU]
  intro S hS
  have hQ : (Q k).card = k := by
    unfold Q
    rw [Finset.card_image_of_injective _ (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime).injective,
      Finset.card_range]
  let D := (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))
  change D.card + S.card ≤ (Q k).card
  by_cases hc : D.card = 0
  · simpa [hc] using Finset.card_le_card hS
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hxg,hdiv⟩ := Finset.mem_filter.mp hx
  obtain ⟨h0,h1⟩ := Finset.mem_Ioo.mp hxg
  have hs : S ⊆ Finset.Ioo 0 g := by
    intro p hp
    have hprime : p.Prime := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hS hp)
      exact Nat.prime_nth_prime _
    apply Finset.mem_Ioo.mpr
    refine ⟨hprime.pos,?_⟩
    rcases hprime.dvd_mul.mp (hdiv p hp) with hx'|hx'
    · exact (Nat.le_of_dvd h0 hx').trans_lt h1
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hx'
      omega
  have hsd := Finset.card_le_card hs
  have hdd : D.card ≤ (Finset.Ioo 0 g).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Ioo] at hsd hdd
  omega

theorem linear_density (C : ℕ) (hC : 0 < C) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ G : ℕ, G ≤ C*k →
      ∃ L : Finset ℕ, G ≤ A * L.card ∧ ∀ g ∈ L, anchored k g := by
  refine ⟨C*16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 16] with k hk
  intro G hG
  let f (i : ℕ) := 2*i+4
  have hi : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  refine ⟨(Finset.range (k/8)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_range, mul_assoc]
    have h : k ≤ 8 * (k / 8) + 7 := by omega
    exact hG.trans (Nat.mul_le_mul_left _ (by omega))
  · intro g hg
    obtain ⟨i,hik,rfl⟩ := Finset.mem_image.mp hg
    have hi' := Finset.mem_range.mp hik
    unfold f
    exact anchored_small _ _ (by omega) (by omega) (by omega)
#print axioms linear_density
end Blue854