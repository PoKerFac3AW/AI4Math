import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
theorem rosser_descending_edge_sum : ∀ (U Y : Finset ℕ) (C : ℕ → Finset ℕ) (V : ℕ → ℝ),
    (∀ d ∈ U, 1 ≤ d) →
    (∀ d ∈ U, ∀ p ∈ C d, p.Prime ∧ (d = 1 ∨ p < d.minFac) ∧ d*p ∈ Y) →
    (∀ y ∈ Y, 2 ≤ y ∧ y/y.minFac ∈ U ∧ y.minFac ∈ C (y/y.minFac)) →
    (∀ y ∈ Y, V y = V y.minFac) →
    (∑ d ∈ U, ∑ p ∈ C d, V p / (d*p:ℕ)) = ∑ y ∈ Y, V y / y := by
  intro U Y C V hu hto hfrom hv
  have hmin (d p : ℕ) (hd : d ∈ U) (hp : p ∈ C d) : (d*p).minFac = p := by
    obtain ⟨hr,horder,_⟩ := hto d hd p hp
    have hd2 : 2 ≤ d*p := hr.two_le.trans (Nat.le_mul_of_pos_left _ (hu d hd))
    have hpr := Nat.minFac_prime (show d*p ≠ 1 by omega)
    apply le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left p d))
    rcases hpr.dvd_mul.mp (Nat.minFac_dvd (d*p)) with h|h
    · rcases horder with h1|hlt
      · exact (hpr.not_dvd_one (h1 ▸ h)).elim
      · exact hlt.le.trans (Nat.minFac_le_of_dvd hpr.two_le h)
    · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).ge
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => x.1*x.2) (fun y _ => ⟨y/y.minFac,y.minFac⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,p⟩ h
    obtain ⟨hd,hp⟩ := Finset.mem_sigma.mp h
    exact (hto d hd p hp).2.2
  · intro y hy
    exact Finset.mem_sigma.mpr (hfrom y hy).2
  · rintro ⟨d,p⟩ h
    obtain ⟨hd,hp⟩ := Finset.mem_sigma.mp h
    dsimp
    rw [hmin d p hd hp, Nat.mul_div_cancel _ (hto d hd p hp).1.pos]
  · intro y _
    exact Nat.div_mul_cancel (Nat.minFac_dvd y)
  · rintro ⟨d,p⟩ h
    obtain ⟨hd,hp⟩ := Finset.mem_sigma.mp h
    dsimp
    rw [hv _ (hto d hd p hp).2.2, hmin d p hd hp]
#print axioms rosser_descending_edge_sum

