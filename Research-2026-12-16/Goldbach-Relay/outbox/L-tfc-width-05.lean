import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

theorem Conjectures.Tfc.Width05 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ (t : ℝ) (x z : X), 0 < t → x ∈ K → z ∈ K → A z = f 0 → A x + t * h x = f t → h x ≤ (f t - f 0) / t ∧ (f t - f 0) / t ≤ h z) := by
  intro X K A h f hf t x z ht hx hz hAz hAx
  have hf0_le : f 0 ≤ A x := by
    have hmem : A x ∈ Set.image (fun y => A y + (0 : ℝ) * h y) K := by
      refine ⟨x, hx, ?_⟩
      ring
    exact (hf 0).2 hmem
  have hft_le : f t ≤ A z + t * h z := by
    have hmem : A z + t * h z ∈ Set.image (fun y => A y + t * h y) K := ⟨z, hz, rfl⟩
    exact (hf t).2 hmem
  constructor
  · rw [le_div_iff₀ ht]
    linarith
  · rw [div_le_iff₀ ht]
    linarith
