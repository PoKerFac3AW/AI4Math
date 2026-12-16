import BlueMellinLeft
open Complex Filter Set MeasureTheory
open scoped Topology ContDiff
namespace GoldbachShortInterval

private theorem deriv_test {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    ContDiff ℝ ∞ (deriv f) ∧ (∀ x < a, deriv f x = 0) ∧ (∀ x > b, deriv f x = 0) := by
  refine ⟨ContDiff.deriv' (n:=∞) (by simpa using hf), ?_, ?_⟩
  · intro x hx
    have e : f =ᶠ[𝓝 x] fun _ => 0 := (eventually_lt_nhds hx).mono fun y hy => hl y hy
    rw [e.deriv_eq, deriv_const]
  · intro x hx
    have e : f =ᶠ[𝓝 x] fun _ => 0 := (eventually_gt_nhds hx).mono fun y hy => hr y hy
    rw [e.deriv_eq, deriv_const]

theorem compact_mellin_parts (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0)
    {s : ℂ} (hs : s ≠ 0) :
    mellin (deriv f) (s+1) = -s * mellin f s := by
  obtain ⟨hd,dl,dr⟩ := deriv_test hf hl hr
  let F (x : ℝ) := (x : ℂ)^s * f x
  let g (x : ℝ) := (x : ℂ)^(s-1) * f x
  let j (x : ℝ) := (x : ℂ)^s * deriv f x
  have hg : IntegrableOn g (Ioi 0) := (compact_mellin_data f hf.continuous ha hl hr).2 s
  have hj : IntegrableOn j (Ioi 0) := by
    simpa only [MellinConvergent, add_sub_cancel_right, smul_eq_mul, j] using
      (compact_mellin_data _ hd.continuous ha dl dr).2 (s+1)
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have he : F =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ha] with x hx
      simp [F, hl x hx]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F (s * g x + j x) x := by
    intro x hx
    have hxp : 0 < x := hx
    simpa only [F,g,j,mul_assoc] using! (hasDerivAt_ofReal_cpow_const hxp.ne' hs).mul
      ((hf.differentiable (by simp)) x).hasDerivAt
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop b] with x hx
    simp [F, hr x hx]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder ((hg.const_mul s).add hj) hlim
  rw [integral_add (hg.const_mul s) hj, integral_const_mul] at h
  have hz : F 0 = 0 := by simp [F,hl _ ha]
  rw [hz, sub_zero] at h
  simp only [mellin, add_sub_cancel_right, smul_eq_mul]
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

theorem compact_mellin_strip (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 2 → 0 < |s.im| →
      ‖mellin f s‖ ≤ D/|s.im|^2 := by
  obtain ⟨hd,dl,dr⟩ := deriv_test hf hl hr
  obtain ⟨hdd,ddl,ddr⟩ := deriv_test hd dl dr
  let g := deriv (deriv f)
  let K (s : ℂ) (x : ℝ) := (x : ℂ)^(s-1) * g x
  have hi (s : ℂ) : IntegrableOn (K s) (Ioi 0) :=
    (compact_mellin_data g hdd.continuous ha ddl ddr).2 s
  let B (x : ℝ) := ‖K 1 x‖ + ‖K 4 x‖
  have hb : IntegrableOn B (Ioi 0) := (hi 1).norm.add (hi 4).norm
  refine ⟨∫ x in Ioi (0:ℝ), B x, integral_nonneg (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro s hlo hhi ht
  have h1 : s ≠ 0 := by intro e; simp [e] at ht
  have h2 : s+1 ≠ 0 := by intro e; have he := congrArg Complex.im e; simp at he; simp [he] at ht
  have hpt (x : ℝ) (hx : 0 < x) : ‖K (s+2) x‖ ≤ B x := by
    simp only [B, K, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, add_re, one_re, re_ofNat]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [sub_self, Real.rpow_zero]
    rcases le_total x 1 with h|h
    · exact (Real.rpow_le_one hx.le h (by linarith : 0 ≤ s.re+2-1)).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re+2-1 ≤ (4:ℝ)-1)).trans
        (le_add_of_nonneg_left (by norm_num))
  have hbd : ‖mellin g (s+2)‖ ≤ ∫ x in Ioi (0:ℝ), B x :=
    norm_integral_le_of_norm_le hb (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpt x hx)
  rw [show s+2 = s+1+1 by ring] at hbd
  unfold g at hbd
  rw [compact_mellin_parts _ hd ha dl dr h2, compact_mellin_parts _ hf ha hl hr h1,
      norm_mul,norm_mul,norm_neg,norm_neg] at hbd
  rw [le_div_iff₀ (by positivity)]
  have hm : |s.im| ≤ ‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  calc
    _ = |s.im| * (|s.im| * ‖mellin f s‖) := by ring
    _ ≤ ‖s+1‖ * (‖s‖ * ‖mellin f s‖) := by gcongr; exact Complex.abs_im_le_norm s
    _ ≤ _ := hbd

#print axioms compact_mellin_parts
#print axioms compact_mellin_strip
end GoldbachShortInterval