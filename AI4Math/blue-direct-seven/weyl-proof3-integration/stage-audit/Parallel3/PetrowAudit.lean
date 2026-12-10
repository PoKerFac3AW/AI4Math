import Parallel3.PetrowWeylFromMoment

open Finset Complex Filter
open scoped BigOperators Topology
noncomputable section
namespace Parallel3.Weyl

/-- Only the actual sixth-moment *size* is assumed; integrability and the
analytic local evaluation inequality are established without arithmetic hypotheses.
Distinguish this conditional theorem from the still-open full Goldbach task. -/
theorem frozen_weyl_from_size
    (hmom : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ t : ℝ, M χ t ≤ B * (K q t)^(1+δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ t : ℝ, ∃ L : ℂ,
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
          χ (k : ZMod q) * (((k:ℝ)^(-((1:ℝ)/2)):ℝ):ℂ) *
            Complex.exp (-I * ((t*Real.log (k:ℝ):ℝ):ℂ))) atTop (𝓝 L) ∧
        ‖L‖ ≤ C * ((q:ℝ)*(1+|t|))^(1/6+ε) := by
  intro ε he
  obtain ⟨A,hA,H⟩ := weyl_point_of_sixth_moment (fun δ hd => by
    obtain ⟨B,hB,hH⟩ := hmom δ hd
    exact ⟨B,hB,fun q _ hq χ hχ t =>
      ⟨Parallel4Weyl.primitive_sixth_integrable hq χ hχ t, hH q hq χ hχ t⟩⟩) ε he
  let p : ℝ := 1/6+ε
  have hp : 0 ≤ p := by dsimp [p]; linarith
  refine ⟨A*(2:ℝ)^p, by positivity, ?_⟩
  intro q _ hq χ hχ t
  have hn : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.IsPrimitive,h,DirichletCharacter.conductor_one] at hχ
    omega
  refine ⟨χ.LFunction (point t), PetrowYoungLValue.frozen_character_limit χ hn t, ?_⟩
  have hK : K q t ≤ (2:ℝ)*((q:ℝ)*(1+|t|)) := by
    unfold K
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg t)]
  have hK0 : 0 ≤ K q t := (show (0:ℝ) ≤ 1 by norm_num).trans (K_ge_one t)
  calc
    _ ≤ A*(K q t)^p := H q hq χ hχ t
    _ ≤ A*((2:ℝ)*((q:ℝ)*(1+|t|)))^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK0 hK hp) hA.le
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end Parallel3.Weyl

#print axioms Parallel3.Weyl.primitive_local_evaluation
#print axioms Parallel3.Weyl.weyl_point_of_sixth_moment
#print axioms Parallel3.Weyl.frozen_weyl_from_size
