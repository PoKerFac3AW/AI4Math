import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
import RoughFifthLongProgression

open Finset Filter

namespace RoughFifthSwitch

/-- The ordinary Möbius estimate used by the short model, from the unconditional
Mertens theorem in DeepMind's formal-papers at 49b5d41. -/
theorem moebiusPrefix_log_saving (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j := by
  obtain ⟨C,hC,hM⟩ := ArithmeticFunction.exists_mertens_poly_bound (j : ℝ)
  refine ⟨C,hC,fun m hm => ?_⟩
  have hs : Icc 1 m = Ioc 0 m := by ext n; simp; omega
  simpa only [PaperLib.ArithmeticFunction.mertens_def, Nat.floor_natCast,
    hs, moebiusPrefix, Real.rpow_natCast] using hM (m : ℝ) (by exact_mod_cast hm)

/-- At every sufficiently large even N, the difference between the actual
Blue count and its full singular main term equals the reduced signed sum
up to an arbitrarily small multiple of N/log² N. -/
theorem blue_count_main_reduced_modulus_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ -
        ∑ m ∈ (Ioc (shortSwitchLevel N) N).filter
          (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_count_main_modulus_error ε hε moebiusPrefix_log_saving] with N hN hEven
  simpa only [long_modulus_sum_eq_reduced N (shortSwitchLevel N) (blueCut N)] using hN hEven

#print axioms moebiusPrefix_log_saving
#print axioms blue_count_main_reduced_modulus_error

/-- Absolute cancellation in the part of Blue's signed long sum accessible
to Bombieri–Vinogradov. Uniform in the upper endpoint, for each fixed θ<1/2. -/
theorem blue_modulus_band_subHalf {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, shortSwitchLevel N ≤ D →
      (D : ℝ) ≤ (N : ℝ)^θ →
      |∑ m ∈ Ioc (shortSwitchLevel N) D,
        (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) :=
  blue_modulus_band_subHalf_of_prefix hθ hhalf ε hε moebiusPrefix_log_saving

#print axioms blue_modulus_band_subHalf

/-- For example D=⌊N^0.49⌋ leaves only moduli strictly above N^0.49, below
N/3, squarefree and coprime to N. The bound is for the actual Blue prime count. -/
theorem blue_count_main_subHalf_tail {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, shortSwitchLevel N ≤ D →
      (D : ℝ) ≤ (N : ℝ)^θ →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ -
        ∑ m ∈ (Ioc D N).filter (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_count_main_modulus_error (ε/2) (half_pos hε) moebiusPrefix_log_saving,
    blue_modulus_band_subHalf hθ hhalf (ε/2) (half_pos hε),eventually_ge_atTop (1 : ℕ)]
    with N hClose hBand hN hEven D hLo hD
  dsimp only
  rw [← long_modulus_sum_eq_reduced N D (blueCut N)]
  let f := fun m : ℕ => (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m
  have hDN := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (square_of_subHalf_level hhalf.le hN hD)
  have heq := Finset.sum_Ioc_consecutive f hLo hDN
  have h₁ := hClose hEven
  have h₂ := hBand hEven D hLo hD
  dsimp only at h₁
  dsimp only [f] at heq
  rw [← heq] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms blue_count_main_subHalf_tail

end RoughFifthSwitch
