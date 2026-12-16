import BlueEntireRectangle
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace GoldbachShortInterval
noncomputable section

/-- The endpoint conditions are eventual vanishing of the modulated test,
not estimates for the Mellin transform. -/
theorem compact_mellin_data (f : ℝ → ℂ) (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    (∀ s, AnalyticAt ℂ (mellin f) s) ∧ (∀ s, MellinConvergent f s) := by
  have hloc : LocallyIntegrableOn f (Ioi 0) := hf.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have ht (A : ℝ) : f =O[atTop] (fun x : ℝ => x ^ (-A)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop b] with x hx
    simp [hr x hx]
  have hb (B : ℝ) : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-B)) := by
    apply IsBigO.of_bound 1
    filter_upwards [(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx
    simp [hl x hx]
  have hd : Differentiable ℂ (mellin f) := fun s =>
    mellin_differentiableAt_of_isBigO_rpow hloc (ht (s.re+1)) (by linarith)
      (hb (s.re-1)) (by linarith)
  exact ⟨fun s => hd.analyticAt s, fun s =>
    mellinConvergent_of_isBigO_rpow hloc (ht (s.re+1)) (by linarith)
      (hb (s.re-1)) (by linarith)⟩

theorem compact_mellin_rectangle (hRH : RiemannHypothesis) {u v : ℝ}
    (hu : u < 0) (hv : 0 < v)
    (hsafe : ∀ z : ℂ, z.re=1/2 → riemannZeta z=0 → z.im≠u ∧ z.im≠v)
    (f : ℝ → ℂ) (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    rectangleBoundary (-1/2) 2 u v (fun s => (-logDeriv riemannZeta s) * mellin f s) =
      (2*Real.pi*I) * (mellin f 1 - ∑ i ∈ zetaZeroCopies (smoothedZeroCut u v), mellin f i.1) :=
  entireRectangle_residue hRH hu hv _ (compact_mellin_data f hf ha hl hr).1 hsafe

theorem compact_mellin_inv (f : ℝ → ℂ) (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0)
    (σ : ℝ) (hs : VerticalIntegrable (mellin f) σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin f) x = f x :=
  mellinInv_mellin_eq σ f hx ((compact_mellin_data f hf ha hl hr).2 σ) hs hf.continuousAt

#print axioms compact_mellin_rectangle
#print axioms compact_mellin_inv
end
end GoldbachShortInterval