import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

theorem Conjectures.Tfc.Width03 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ConcaveOn ℝ Set.univ f) := by
  intro X K A h f hf
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ a b ha hb hab
  obtain ⟨x, hxK, hxeq⟩ := (hf (a • t₁ + b • t₂)).1
  have h1 : f t₁ ≤ A x + t₁ * h x := (hf t₁).2 ⟨x, hxK, rfl⟩
  have h2 : f t₂ ≤ A x + t₂ * h x := (hf t₂).2 ⟨x, hxK, rfl⟩
  simp only [smul_eq_mul] at hxeq ⊢
  have hlin : a * (A x + t₁ * h x) + b * (A x + t₂ * h x) = A x + (a * t₁ + b * t₂) * h x := by
    have hA : a * A x + b * A x = A x := by
      rw [← add_mul, hab, one_mul]
    linarith
  nlinarith
