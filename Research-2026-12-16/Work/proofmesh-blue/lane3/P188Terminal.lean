import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
theorem p188_seed_terminal : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T) →
  ∀ A ∈ F, ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
  (∀ E ∈ F.erase A, ∃ r ∈ E, r ∈ R) →
  ∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (∀ r ∈ B, r ∈ R → dist r a = 1) ∧
    ∀ b ∈ B, dist b a ≠ 1 →
      ∃ S : Finset ℂ, S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      a ∈ S ∧ b ∈ S ∧ S.card < F.card ∧ ∃ C ∈ F.erase A, C ≠ B ∧ Disjoint C S ∧
        ∀ y ∈ C, ∃ s ∈ S, dist y s = 1 :=
by
  classical
  intro Q F ht A ha R hr hi hh a hA
  obtain ⟨T, h0, hT⟩ := ht R hr hi
  obtain ⟨_, _, _, _, D, hd, _, hd0, hdx⟩ := hT ∅ h0
  have he : D = A := by
    by_contra hn
    obtain ⟨r, hrd, hrR⟩ := hh D (Finset.mem_erase.mpr ⟨hn, hd⟩)
    obtain ⟨s, hs, _⟩ := hd0 r hrd hrR
    exact Finset.notMem_empty s hs
  subst D
  have has : ({a} : Finset ℂ) ∈ T := (hdx a hA (by simp)).2
  obtain ⟨_, _, _, _, B, hb, hba, hbr, hbxt⟩ := hT {a} has
  have hab : a ∉ B := fun h => Finset.disjoint_left.mp hba h (by simp)
  refine ⟨B, Finset.mem_erase.mpr ⟨fun e => hab (e.symm ▸ hA), hb⟩, hab, ?_, ?_⟩
  · intro r h h'
    simpa using hbr r h h'
  intro b h hb'
  have habT := (hbxt b h (by simpa using hb')).2
  let U := T.filter (fun S => a ∈ S ∧ b ∈ S)
  have hU : U.Nonempty := ⟨insert b {a}, Finset.mem_filter.mpr ⟨habT, by simp⟩⟩
  obtain ⟨S, hs, hmax⟩ := Finset.exists_max_image U Finset.card hU
  obtain ⟨hsT, hsa, hsb⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsq, hsr, hsi, hk, C, hc, hcs, _, hcx⟩ := hT S hsT
  have hpos : 0 < (F.filter (fun B => Disjoint B S)).card :=
    Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hc, hcs⟩⟩
  have hca : C ≠ A := fun e => Finset.disjoint_left.mp hcs (e.symm ▸ hA) hsa
  have hcb : C ≠ B := fun e => Finset.disjoint_left.mp hcs (e.symm ▸ h) hsb
  refine ⟨S, hsq, hsr, hsi, hsa, hsb, by omega, C, Finset.mem_erase.mpr ⟨hca,hc⟩, hcb, hcs, ?_⟩
  intro y hy
  by_contra! hn
  have hyS := Finset.disjoint_left.mp hcs hy
  have hub : insert y S ∈ U := Finset.mem_filter.mpr
    ⟨(hcx y hy hn).2, Finset.mem_insert_of_mem hsa, Finset.mem_insert_of_mem hsb⟩
  have hle := hmax _ hub
  rw [Finset.card_insert_of_notMem hyS] at hle
  omega
#print axioms p188_seed_terminal

