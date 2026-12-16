import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

theorem Conjectures.Tfc.V2F2 : (by
    classical
    exact
      ∀ (P H : Type) [MetricSpace H] [CompleteSpace H] [Nonempty H]
        (T : P → H → H) (γ : ℝ), 0 ≤ γ → γ < 1 →
        (∀ c x y, dist (T c x) (T c y) ≤ γ * dist x y) →
        ∃ h : P → H, (∀ c, T c (h c) = h c) ∧
          (∀ c z, T c z = z → z = h c) ∧
          (∀ c z, dist z (h c) ≤ dist z (T c z)/(1-γ)) ∧
          (∀ c d, dist (h c) (h d) ≤ dist (T c (h d)) (T d (h d))/(1-γ))) := by
  intro P H _ _ _ T γ hγ0 hγ1 hcontr
  let K : NNReal := ⟨γ, hγ0⟩
  have hKlt : K < 1 := by exact_mod_cast hγ1
  have hCW : ∀ c : P, ContractingWith K (T c) := by
    intro c
    refine ⟨hKlt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact hcontr c x y
  let h : P → H := fun c => (hCW c).fixedPoint (T c)
  have hfix : ∀ c : P, T c (h c) = h c := fun c =>
    (hCW c).fixedPoint_isFixedPt
  have huniq : ∀ c : P, ∀ z : H, T c z = z → z = h c := fun c z hz =>
    (hCW c).fixedPoint_unique hz
  have hres : ∀ c : P, ∀ z : H, dist z (h c) ≤ dist z (T c z) / (1 - γ) := by
    intro c z
    have htri : dist z (h c) ≤ dist z (T c z) + dist (T c z) (h c) := dist_triangle z (T c z) (h c)
    have hstep : dist (T c z) (h c) ≤ γ * dist z (h c) := by
      calc dist (T c z) (h c) = dist (T c z) (T c (h c)) := by rw [hfix c]
        _ ≤ γ * dist z (h c) := hcontr c z (h c)
    have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
    rw [le_div_iff₀ hpos]
    nlinarith
  refine ⟨h, hfix, huniq, hres, ?_⟩
  intro c d
  have h1 : dist (h c) (h d) ≤ dist (h d) (T c (h d)) / (1 - γ) := by
    rw [dist_comm]
    exact hres c (h d)
  have h2 : dist (h d) (T c (h d)) = dist (T c (h d)) (T d (h d)) := by
    rw [dist_comm, hfix d]
  rw [h2] at h1
  exact h1
