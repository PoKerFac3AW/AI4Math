import BlueGmIntegrated

open Finset MeasureTheory Filter BlueGmIntegrated BlueGmBlock BlueCellAccounting
open scoped Topology
namespace BlueGmFinite
noncomputable section
set_option maxHeartbeats 1000000

lemma clipped (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hg : ∀ n, ContinuousOn (g n) core) (hp : ∀ n u, 0 ≤ g n u)
    (hf : ContinuousOn f core) (hf' : ∀ u, 0 ≤ f u)
    (hl : ∀ u ∈ core, Tendsto (fun n => g n u) atTop (𝓝 (f u)))
    (C : ℝ) (hb : ∀ᶠ n in atTop, ∫ u in core, g n u ≤ C) :
    ∫ u in core, f u ≤ C := by
  let F := fun n u => min (g n u) (f u)
  have hc (n) : ContinuousOn (F n) core := (hg n).inf hf
  have hi (n) : IntegrableOn (F n) core := (hc n).integrableOn_compact isCompact_Icc
  have hfi : IntegrableOn f core := hf.integrableOn_compact isCompact_Icc
  have hlim : Tendsto (fun n => ∫ u in core, F n u) atTop (𝓝 (∫ u in core, f u)) := by
    refine tendsto_integral_of_dominated_convergence f (fun n => (hi n).aestronglyMeasurable)
      hfi ?_ ?_
    · intro n
      exact Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (show 0 ≤ F n u from le_min (hp n u) (hf' u))]
        exact min_le_right _ _
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
      simpa only [min_self] using (hl u hu).min (tendsto_const_nhds (x := f u))
  apply le_of_tendsto hlim
  filter_upwards [hb] with n hn
  exact (integral_mono (hi n) ((hg n).integrableOn_compact isCompact_Icc)
    (fun u => min_le_left _ _)).trans hn

def grid (j : ℕ) (f : ℝ → ℂ) (u : ℝ) :=
  ∑ i ∈ block j, ‖f ((i:ℝ)+u)‖^2

lemma inside (j i : ℕ) (hi : i ∈ block j) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (i:ℝ)+u ∈ Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)) := by
  have h₁ : (2:ℝ)^j ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
  have h₂ : (i:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast (mem_Ico.mp hi).2
  exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

lemma grid_cont (j : ℕ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)))) :
    ContinuousOn (grid j f) core := by
  unfold grid
  apply continuousOn_finsetSum
  intro i hi
  exact ((hf.comp (continuous_const.add continuous_id).continuousOn (fun u hu =>
    inside j i hi (show u ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hu.1],by linarith [hu.2]⟩))).norm.pow 2)

lemma grid_bound (j : ℕ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)))) :
    (∫ u in core, grid j f u) ≤ ∫ x in (2:ℝ)^j..(2:ℝ)^(j+1), ‖f x‖^2 := by
  let g := fun x => ‖f x‖^2
  have hc (i : ℕ) (hi : i ∈ block j) : ContinuousOn g (Set.Icc (i:ℝ) ((i:ℝ)+1)) := by
    apply (hf.norm.pow 2).mono
    intro y hy
    have h1 := inside j i hi (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    have h2 := inside j i hi (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
    exact ⟨by linarith [h1.1,hy.1],by linarith [h2.2,hy.2]⟩
  have hcell (i : ℕ) (hi : i ∈ block j) :
      IntervalIntegrable g volume (i:ℝ) ((i:ℝ)+1) :=
    (hc i hi).intervalIntegrable_of_Icc (by linarith)
  have hinner (i : ℕ) (hi : i ∈ block j) :
      IntegrableOn (fun u => g (i+u)) core := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (hc i hi).comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  unfold grid
  rw [integral_finsetSum (block j) hinner]
  have hs := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun n : ℕ => (n:ℝ)) (f := g)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))
    (fun i hi => by rw [Nat.cast_succ]; exact hcell i (Finset.mem_Ico.mpr hi))
  push_cast at hs
  refine le_trans ?_ hs.le
  apply sum_le_sum
  intro i hi
  change (∫ u in core, g (i+u)) ≤ ∫ x in (i:ℝ)..(i:ℝ)+1, g x
  rw [show core = Set.Icc (1/4:ℝ) (3/4) from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4),
      intervalIntegral.integral_comp_add_left g (i:ℝ)]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (hcell i hi)

theorem pass (j h : ℕ) (hh : h < 2^j) (f : ℕ → ℝ → ℂ)
    (hf : ∀ n, ContinuousOn (f n) (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1))))
    (hl : ∀ i ∈ block j, ∀ u ∈ core, Tendsto (fun n => f n ((i:ℝ)+u)) atTop
      (𝓝 (critical (2^j) i h u)))
    (C : ℝ) (hb : ∀ᶠ n in atTop, (∫ x in (2:ℝ)^j..(2:ℝ)^(j+1), ‖f n x‖^2) ≤ C) :
    ∫ u in core, spectral j h u ≤ C := by
  refine clipped (fun n => grid j (f n)) _ (fun n => grid_cont j _ (hf n))
    (fun n u => sum_nonneg fun _ _ => sq_nonneg _) (cont_spectral j h hh)
    (fun u => sum_nonneg fun _ _ => sq_nonneg _) ?_ C ?_
  · intro u hu
    exact tendsto_finsetSum _ (fun i hi => (hl i hi u hu).norm.pow 2)
  · filter_upwards [hb] with n hn
    exact (grid_bound _ _ (hf n)).trans hn
end
end BlueGmFinite
#print axioms BlueGmFinite.pass
