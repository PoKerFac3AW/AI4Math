import ProofMeshCentralZeroPhase
import ProofMeshCentralZeroCounting
import ProofMeshCentralZeroSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PMCentralSmoothing

open PMCentralZeros

noncomputable def finiteAnalyticCosine (N : ℕ) (x lo hi : ℝ) : ℝ :=
  ∑ ρ ∈ bandFinset 3 N, PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x) *
    evenAnalyticWindow lo hi ρ.im

private theorem sharp_sum_eq_raw_difference (N : ℕ) (x lo hi : ℝ)
    (hLo : 3 ≤ lo) (hOrder : lo ≤ hi) (hHi : hi ≤ N) :
    (∑ ρ ∈ bandFinset 3 N, PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x) *
       sharpWindow lo hi (|ρ.im|)) = rawCosineSum x hi - rawCosineSum x lo := by
  classical
  let S := bandFinset 3 N
  let v (ρ : ℂ) := PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x)
  have hs : S.filter (fun ρ => lo < |ρ.im| ∧ |ρ.im| ≤ hi) =
      bandFinset 0 hi \ bandFinset 0 lo := by
    ext ρ
    rw [Finset.mem_filter, Finset.mem_sdiff, show S = bandFinset 3 N from rfl,
      mem_bandFinset, mem_bandFinset, mem_bandFinset]
    constructor
    · rintro ⟨⟨hz, hr, hp, _⟩, hl, hh⟩
      exact ⟨⟨hz, hr, (by norm_num : (0 : ℝ) ≤ 3).trans_lt hp, hh⟩,
        fun ho => (not_lt_of_ge ho.2.2.2) hl⟩
    · rintro ⟨⟨hz, hr, hp, hh⟩, hnot⟩
      have hl : lo < |ρ.im| := lt_of_not_ge (fun hle => hnot ⟨hz, hr, hp, hle⟩)
      exact ⟨⟨hz, hr, hLo.trans_lt hl, hh.trans hHi⟩, hl, hh⟩
  have hsub : bandFinset 0 lo ⊆ bandFinset 0 hi := by
    intro ρ hρ
    obtain ⟨hz, hr, hp, hle⟩ := (mem_bandFinset 0 lo ρ).mp hρ
    exact (mem_bandFinset 0 hi ρ).mpr ⟨hz, hr, hp, hle.trans hOrder⟩
  change (∑ ρ ∈ S, v ρ * sharpWindow lo hi (|ρ.im|)) = _
  simp only [sharpWindow_eq_indicator hOrder, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hs]
  unfold rawCosineSum
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsub)

/-- Explicit error for replacing the sharp zero-sum difference by the
finite analytic window, including both signs of the ordinate. -/
theorem raw_difference_analytic_error (N w : ℕ) (x lo hi : ℝ) (hN : 3 ≤ N)
    (hLo : 3 ≤ lo) (hOrder : lo ≤ hi) (hHi : hi ≤ N)
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    |(rawCosineSum x hi - rawCosineSum x lo) - finiteAnalyticCosine N x lo hi| ≤
      (24 / Real.log (14 / 13 : ℝ)) * (2 * (w : ℝ) + 1) * Real.log N +
      (2 * Real.exp (-(w : ℝ)) + Real.exp (-lo)) *
        ((18 / Real.log (14 / 13 : ℝ)) * (N : ℝ) * Real.log N) := by
  classical
  let S := bandFinset 3 N
  let ε := 2 * Real.exp (-(w : ℝ)) + Real.exp (-lo)
  let K := (12 / Real.log (14 / 13 : ℝ)) * (2 * (w : ℝ) + 1) * Real.log N
  have hShape (ρ : ℂ) (hρ : ρ ∈ S) :
      ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ N :=
    ((mem_bandFinset 3 N ρ).mp hρ).2
  have hEndpoint (a : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => a - (w : ℝ) < |ρ.im| ∧ |ρ.im| ≤ a + (w : ℝ)),
        PMCentralZeros.multiplicity ρ) ≤ K := by
    have hh := PMCentralZeroCount.window_count_le_mul_log_of_zeta_envelope
      (S.filter (fun ρ => a - (w : ℝ) < |ρ.im| ∧ |ρ.im| ≤ a + (w : ℝ))) N (2 * w)
      (a - (w : ℝ)) hN (fun ρ hρ => hShape ρ (Finset.mem_filter.mp hρ).1)
      (by
        intro ρ hρ
        have hm := (Finset.mem_filter.mp hρ).2
        exact ⟨hm.1, by push_cast; linarith only [hm.2]⟩) hEnvelope
    simpa [K, PMCentralZeroCount.multiplicity, PMCentralZeros.multiplicity] using hh
  have hCount : (∑ ρ ∈ S, PMCentralZeros.multiplicity ρ) ≤
      (18 / Real.log (14 / 13 : ℝ)) * (N : ℝ) * Real.log N :=
    PMCentralZeroCount.band_count_le_mul_log_of_zeta_envelope S N hN hShape hEnvelope
  have hError := abs_sharp_sub_analytic_le S Complex.im PMCentralZeros.multiplicity
    (fun ρ => Real.cos (ρ.im * Real.log x)) lo hi (w : ℝ) hOrder
    (fun ρ _ => by unfold PMCentralZeros.multiplicity; positivity)
    (fun ρ _ => Real.abs_cos_le_one _)
  change |(∑ ρ ∈ bandFinset 3 N, PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x) *
      sharpWindow lo hi (|ρ.im|)) - finiteAnalyticCosine N x lo hi| ≤ _ at hError
  rw [sharp_sum_eq_raw_difference N x lo hi hLo hOrder hHi] at hError
  have hScaled := mul_le_mul_of_nonneg_left hCount (show 0 ≤ ε by unfold ε; positivity)
  have hTotal : |(rawCosineSum x hi - rawCosineSum x lo) - finiteAnalyticCosine N x lo hi| ≤
      K + K + ε * ((18 / Real.log (14 / 13 : ℝ)) * (N : ℝ) * Real.log N) := hError.trans (by
    have h₁ := hEndpoint lo
    have h₂ := hEndpoint hi
    linarith only [h₁, h₂, hScaled])
  have hK : K + K = (24 / Real.log (14 / 13 : ℝ)) * (2 * (w : ℝ) + 1) * Real.log N := by
    unfold K
    ring
  simpa only [hK, ε] using hTotal

end PMCentralSmoothing

#print axioms PMCentralSmoothing.raw_difference_analytic_error

namespace PMCentralSmoothing

open Filter

noncomputable def width (n : ℕ) : ℕ := ⌈Real.log (n : ℝ)⌉₊

noncomputable def outerHeight (n : ℕ) : ℕ := n + width n

noncomputable def comparisonBudget (N w : ℕ) (lo : ℝ) : ℝ :=
  (24 / Real.log (14 / 13 : ℝ)) * (2 * (w : ℝ) + 1) * Real.log N +
  (2 * Real.exp (-(w : ℝ)) + Real.exp (-lo)) *
    ((18 / Real.log (14 / 13 : ℝ)) * (N : ℝ) * Real.log N)

/-- The endpoint comparison costs o(n) at the actual central cutoff,
uniformly in the upper height. -/
theorem comparison_budget_eventually_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let lo := (n : ℝ) / (Real.log n) ^ 2
      3 ≤ lo ∧ comparisonBudget (outerHeight n) (width n) lo ≤ ε * (n : ℝ) := by
  let d := Real.log (14 / 13 : ℝ)
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow (k : ℕ) : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / (n : ℝ)) atTop (nhds 0) := by
    have hr : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    exact hr.comp tendsto_natCast_atTop_atTop
  have hScale : Tendsto (fun n : ℕ => (500 / d) * (Real.log (n : ℝ) ^ 2 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := 500 / d)).mul (hPow 2))
  filter_upwards [eventually_ge_atTop (3 : ℕ), hLog.eventually (eventually_ge_atTop (3 : ℝ)),
    (hPow 3).eventually (gt_mem_nhds zero_lt_one), hScale.eventually (gt_mem_nhds hε)]
    with n hn hL hCube hSmall
  let w := width n
  let N := outerHeight n
  let lo := (n : ℝ) / (Real.log n) ^ 2
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  have hLoLog : Real.log (n : ℝ) ≤ lo := by
    apply (le_div_iff₀ (pow_pos hL0 2)).mpr
    have h := (div_lt_iff₀ hn0).mp hCube
    nlinarith only [h]
  have hwL : Real.log (n : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
  have hwL' : (w : ℝ) ≤ Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one hL0.le).le
  have hwN : (w : ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hn0]
  have hN_eq : (N : ℝ) = (n : ℝ) + (w : ℝ) := by simp [N, outerHeight, w]
  have hNpos : 0 < (N : ℝ) := by rw [hN_eq]; positivity
  have hN₂ : (N : ℝ) ≤ 2 * n := by linarith only [hN_eq, hwN]
  have hNlog : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hNpow : (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hh := Real.log_le_log hNpos hNpow
    simpa [Real.log_pow] using hh
  have hNlog0 : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by linarith [hN_eq, show 0 ≤ (w : ℝ) by positivity])
  have hwExp : Real.exp (-(w : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hwL)
    simpa only [Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn0, one_div] using h
  have hloExp : Real.exp (-lo) ≤ 1 / (n : ℝ) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hLoLog)
    simpa only [Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn0, one_div] using h
  have hA : (24 / d) * (2 * (w : ℝ) + 1) * Real.log (N : ℝ) ≤
      (240 / d) * Real.log (n : ℝ) ^ 2 := by
    calc
      _ ≤ (24 / d) * (5 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) := by
        gcongr
        linarith only [hwL', hL]
      _ = _ := by ring
  have hTail : 2 * Real.exp (-(w : ℝ)) + Real.exp (-lo) ≤ 3 / (n : ℝ) := by
    calc
      _ ≤ 2 * (1 / (n : ℝ)) + 1 / (n : ℝ) := by gcongr
      _ = _ := by ring
  have hTail0 : 0 ≤ 2 * Real.exp (-(w : ℝ)) + Real.exp (-lo) := by positivity
  have hB : (2 * Real.exp (-(w : ℝ)) + Real.exp (-lo)) *
      ((18 / d) * (N : ℝ) * Real.log (N : ℝ)) ≤ (216 / d) * Real.log (n : ℝ) := by
    calc
      _ ≤ (3 / (n : ℝ)) * ((18 / d) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ))) := by
        gcongr
      _ = _ := by field_simp [hd.ne', hn0.ne']; ring
  have hLL : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
  have hBudget : comparisonBudget N w lo ≤ (500 / d) * Real.log (n : ℝ) ^ 2 := by
    change (24 / d) * (2 * (w : ℝ) + 1) * Real.log (N : ℝ) +
        (2 * Real.exp (-(w : ℝ)) + Real.exp (-lo)) * ((18 / d) * (N : ℝ) * Real.log (N : ℝ)) ≤ _
    calc
      _ ≤ (240 / d) * Real.log (n : ℝ) ^ 2 + (216 / d) * Real.log (n : ℝ) ^ 2 := by
        have hB' := hB.trans (mul_le_mul_of_nonneg_left hLL (by positivity))
        exact add_le_add hA hB'
      _ ≤ _ := by
        rw [← add_mul]
        gcongr
        field_simp [hd.ne']
        norm_num
  have hSmall' : (500 / d) * Real.log (n : ℝ) ^ 2 ≤ ε * (n : ℝ) :=
    (div_le_iff₀ hn0).mp (by simpa only [mul_div_assoc] using hSmall.le)
  exact ⟨hL.trans hLoLog, hBudget.trans hSmall'⟩

end PMCentralSmoothing

#print axioms PMCentralSmoothing.comparison_budget_eventually_small

namespace PMCentralSmoothing

open Filter PMCentralZeros

/-- On short height windows, the signed sum is controlled directly by the
local multiplicity bound. -/
theorem sharp_difference_abs_le_width (N : ℕ) (x lo hi : ℝ) (hN : 3 ≤ N)
    (hLo : 3 ≤ lo) (hOrder : lo ≤ hi) (hHi : hi ≤ N)
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    |rawCosineSum x hi - rawCosineSum x lo| ≤
      (12 / Real.log (14 / 13 : ℝ)) * (hi - lo + 2) * Real.log N := by
  classical
  let S := bandFinset 3 N
  let F := S.filter (fun ρ => lo < |ρ.im| ∧ |ρ.im| ≤ hi)
  let w := ⌈hi - lo⌉₊
  have hwlo : hi - lo ≤ (w : ℝ) := Nat.le_ceil _
  have hwhi : (w : ℝ) + 1 ≤ hi - lo + 2 := by
    have h : (w : ℝ) < hi - lo + 1 := Nat.ceil_lt_add_one (sub_nonneg.mpr hOrder)
    linarith only [h]
  have heq : (∑ ρ ∈ F, PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x)) =
      rawCosineSum x hi - rawCosineSum x lo := by
    rw [← sharp_sum_eq_raw_difference N x lo hi hLo hOrder hHi]
    simp only [F, S, sharpWindow_eq_indicator hOrder, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hLocal := PMCentralZeroCount.window_count_le_mul_log_of_zeta_envelope F N w lo hN
    (by
      intro ρ hρ
      exact ((mem_bandFinset 3 N ρ).mp (Finset.mem_filter.mp hρ).1).2)
    (by
      intro ρ hρ
      have hh := (Finset.mem_filter.mp hρ).2
      exact ⟨hh.1, hh.2.trans (by linarith only [hwlo])⟩)
    hEnvelope
  rw [← heq]
  calc
    _ ≤ ∑ ρ ∈ F, |PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ F, PMCentralZeros.multiplicity ρ := by
      apply Finset.sum_le_sum
      intro ρ _
      have hm : 0 ≤ PMCentralZeros.multiplicity ρ := by unfold PMCentralZeros.multiplicity; positivity
      rw [abs_mul, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hm).trans_eq (mul_one _)
    _ ≤ (12 / Real.log (14 / 13 : ℝ)) * ((w : ℝ) + 1) * Real.log N := hLocal
    _ ≤ _ := by
      have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      gcongr <;> positivity

/-- Uniform signed bound n/4 for height windows of width at most
(log(14/13)/96) n/log n. -/
theorem short_window_eventually (hEnvelope :
    ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    ∀ᶠ n : ℕ in atTop, ∀ x lo hi : ℝ, 3 ≤ lo → lo ≤ hi → hi ≤ n →
      hi - lo ≤ (Real.log (14 / 13 : ℝ) / 96) * (n : ℝ) / Real.log n →
      rawCosineSum x hi - rawCosineSum x lo ≤ (n : ℝ) / 4 := by
  let d := Real.log (14 / 13 : ℝ)
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hReal : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hNat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    hReal.comp tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun n : ℕ => (24 / d) * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := 24 / d)).mul hNat)
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hSmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hnSmall
  intro x lo hi hLo hOrder hHi hWidth
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hEstimate := sharp_difference_abs_le_width n x lo hi hn hLo hOrder hHi hEnvelope
  have hSmallBound : (24 / d) * Real.log (n : ℝ) ≤ (n : ℝ) / 8 := by
    have h : (24 / d) * Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) :=
      (div_le_iff₀ hnPos).mp (by simpa only [mul_div_assoc] using hnSmall.le)
    linarith only [h]
  calc
    _ ≤ |rawCosineSum x hi - rawCosineSum x lo| := le_abs_self _
    _ ≤ (12 / d) * (hi - lo + 2) * Real.log (n : ℝ) := hEstimate
    _ ≤ (12 / d) * ((d / 96) * (n : ℝ) / Real.log n + 2) * Real.log (n : ℝ) := by
      gcongr
    _ = (n : ℝ) / 8 + (24 / d) * Real.log (n : ℝ) := by field_simp [hd.ne', hlog.ne']; ring
    _ ≤ _ := by linarith only [hSmallBound]

end PMCentralSmoothing

#print axioms PMCentralSmoothing.sharp_difference_abs_le_width
#print axioms PMCentralSmoothing.short_window_eventually


namespace PMCentralSmoothing

open Filter PMCentralZeros

/-- The weighted analytic sum added by one unit of height. -/
theorem analytic_increment_abs_le (N : ℕ) (x lo hi : ℝ) (hN : 3 ≤ N)
    (hLo : 0 ≤ lo) (hOrder : lo ≤ hi)
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    |finiteAnalyticCosine (N + 1) x lo hi - finiteAnalyticCosine N x lo hi| ≤
      (48 / Real.log (14 / 13 : ℝ)) * ((N : ℝ) + 1) * Real.exp (hi - N) := by
  classical
  let w (ρ : ℂ) := PMCentralZeros.multiplicity ρ * Real.cos (ρ.im * Real.log x) *
    evenAnalyticWindow lo hi ρ.im
  let S := bandFinset 3 (N : ℝ)
  let T := bandFinset 3 ((N + 1 : ℕ) : ℝ)
  have hNT : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ N)
  have hsub : S ⊆ T := by
    intro ρ hρ
    obtain ⟨hz, hr, hp, hle⟩ := (mem_bandFinset 3 N ρ).mp hρ
    exact (mem_bandFinset 3 _ ρ).mpr ⟨hz, hr, hp, hle.trans hNT⟩
  have hData (ρ : ℂ) (hρ : ρ ∈ T \ S) :
      ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ (N : ℝ) < |ρ.im| ∧ |ρ.im| ≤ ((N + 1 : ℕ) : ℝ) := by
    obtain ⟨hρT, hρS⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hz, hr, hp, hu⟩ := (mem_bandFinset 3 _ ρ).mp hρT
    exact ⟨hr, hp, lt_of_not_ge (fun hle => hρS ((mem_bandFinset 3 N ρ).mpr ⟨hz, hr, hp, hle⟩)), hu⟩
  have hCount := PMCentralZeroCount.window_count_le_mul_log_of_zeta_envelope (T \ S)
    (N + 1) 1 (N : ℝ) (by omega) (fun ρ hρ => ⟨(hData ρ hρ).1, (hData ρ hρ).2.1, (hData ρ hρ).2.2.2⟩)
    (fun ρ hρ => ⟨(hData ρ hρ).2.2.1, by simpa using (hData ρ hρ).2.2.2⟩) hEnvelope
  have hCount' : (∑ ρ ∈ T \ S, PMCentralZeros.multiplicity ρ) ≤
      (24 / Real.log (14 / 13 : ℝ)) * Real.log ((N : ℝ) + 1) := by
    simpa only [PMCentralZeroCount.multiplicity, PMCentralZeros.multiplicity,
      Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
      show (12 / Real.log (14 / 13 : ℝ)) * 2 = 24 / Real.log (14 / 13 : ℝ) by ring] using hCount
  have heq : (∑ ρ ∈ T \ S, w ρ) =
      finiteAnalyticCosine (N + 1) x lo hi - finiteAnalyticCosine N x lo hi :=
    eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsub)
  have hd : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)).trans (by linarith)
  rw [← heq]
  calc
    _ ≤ ∑ ρ ∈ T \ S, |w ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ T \ S, PMCentralZeros.multiplicity ρ * (2 * Real.exp (hi - N)) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hm : 0 ≤ PMCentralZeros.multiplicity ρ := by unfold PMCentralZeros.multiplicity; positivity
      have hCos := Real.abs_cos_le_one (ρ.im * Real.log x)
      have hWin := analytic_window_le_exp_tail lo hi ρ.im hLo hOrder
      have hExp : Real.exp (hi - |ρ.im|) ≤ Real.exp (hi - N) :=
        Real.exp_le_exp.mpr (sub_le_sub_left (hData ρ hρ).2.2.1.le _)
      dsimp only [w]
      rw [abs_mul, abs_mul, abs_of_nonneg hm]
      calc
        _ ≤ (PMCentralZeros.multiplicity ρ * 1) * (2 * Real.exp (hi - N)) := by
          gcongr
          exact hWin.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))
        _ = _ := by rw [mul_one]
    _ ≤ ((24 / Real.log (14 / 13 : ℝ)) * ((N : ℝ) + 1)) * (2 * Real.exp (hi - N)) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hCount'.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by ring

/-- A summable majorant for increments after height N. -/
theorem analytic_increment_geometric (N j : ℕ) (x lo hi : ℝ) (hN : 3 ≤ N)
    (hLo : 0 ≤ lo) (hOrder : lo ≤ hi)
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    |finiteAnalyticCosine (N + (j + 1)) x lo hi - finiteAnalyticCosine (N + j) x lo hi| ≤
      ((96 / Real.log (14 / 13 : ℝ)) * ((N : ℝ) + 1) * Real.exp (hi - N)) *
        Real.exp (-1 / 2 : ℝ) ^ j := by
  rw [← Nat.add_assoc]
  have hNJ : 3 ≤ N + j := by omega
  have hd : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have h := analytic_increment_abs_le (N + j) x lo hi hNJ hLo hOrder hEnvelope
  push_cast at h
  have hPoly : (N : ℝ) + (j : ℝ) + 1 ≤ ((N : ℝ) + 1) * 2 * Real.exp ((j : ℝ) / 2) := by
    calc
      _ ≤ ((N : ℝ) + 1) * ((j : ℝ) + 1) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      _ ≤ ((N : ℝ) + 1) * (2 * Real.exp ((j : ℝ) / 2)) := by
        gcongr
        linarith only [Real.add_one_le_exp ((j : ℝ) / 2)]
      _ = _ := by ring
  have hExp : Real.exp ((j : ℝ) / 2) * Real.exp (hi - ((N : ℝ) + (j : ℝ))) =
      Real.exp (hi - N) * Real.exp (-1 / 2 : ℝ) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine h.trans ?_
  calc
    _ ≤ (48 / Real.log (14 / 13 : ℝ)) * (((N : ℝ) + 1) * 2 * Real.exp ((j : ℝ) / 2)) *
        Real.exp (hi - ((N : ℝ) + (j : ℝ))) := by
      gcongr
    _ = _ := by
      rw [show (48 / Real.log (14 / 13 : ℝ)) * (((N : ℝ) + 1) * 2 * Real.exp ((j : ℝ) / 2)) *
          Real.exp (hi - ((N : ℝ) + (j : ℝ))) =
          ((96 / Real.log (14 / 13 : ℝ)) * ((N : ℝ) + 1)) *
            (Real.exp ((j : ℝ) / 2) * Real.exp (hi - ((N : ℝ) + (j : ℝ)))) by ring, hExp]
      ring

end PMCentralSmoothing

#print axioms PMCentralSmoothing.analytic_increment_geometric

