import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PMCentralZeroCount

open Metric

noncomputable def multiplicity (ρ : ℂ) : ℝ :=
  ((analyticOrderAt riemannZeta ρ).toNat : ℝ)

/-- Jensen's divisor estimate controls the sum of the exact analytic
multiplicities on any finite subset of the smaller disk. -/
theorem sum_multiplicity_le_jensen {c : ℂ} {r R M : ℝ} (S : Finset ℂ)
    (hr : 0 < r) (hR : r < R) (hM : 1 ≤ M)
    (ha : AnalyticOnNhd ℂ riemannZeta (closedBall c R))
    (hc : riemannZeta c ≠ 0)
    (hs : ∀ ρ ∈ S, ρ ∈ closedBall c r)
    (hMnorm : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ M) :
    (∑ ρ ∈ S, multiplicity ρ) ≤ Real.log (M / ‖riemannZeta c‖) / Real.log (R / r) := by
  classical
  have haSmall : AnalyticOnNhd ℂ riemannZeta (closedBall c r) :=
    ha.mono (closedBall_subset_closedBall hR.le)
  let d := MeromorphicOn.divisor riemannZeta (closedBall c r)
  have hFinite : (Function.support d).Finite := d.finiteSupport (isCompact_closedBall c r)
  let T := S ∪ hFinite.toFinset
  have hSupport : Function.support d ⊆ (T : Set ℂ) := by
    intro z hz
    exact Finset.mem_union_right _ (hFinite.mem_toFinset.mpr hz)
  have hDivisor (z : ℂ) (hz : z ∈ S) : (d z : ℝ) = multiplicity z := by
    dsimp only [d, multiplicity]
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply haSmall (hs z hz)]
    cases analyticOrderAt riemannZeta z using ENat.recTopCoe <;> simp
  have hBound : (↑(∑ᶠ z : ℂ, d z) : ℝ) ≤ Real.log (M / ‖riemannZeta c‖) / Real.log (R / r) := by
    have hRp : 0 < R := hr.trans hR
    have hsmall : 0 < |r| := by rwa [abs_of_pos hr]
    have hrad : |r| < |R| := by rwa [abs_of_pos hr, abs_of_pos hRp]
    have hAn : AnalyticOnNhd ℂ riemannZeta (closedBall c |R|) := by
      simpa only [abs_of_pos hRp] using ha
    have hNorm : ∀ z ∈ sphere c |R|, ‖riemannZeta z‖ ≤ M := by
      simpa only [abs_of_pos hRp] using hMnorm
    have hJ := hAn.sum_divisor_le hsmall hrad hM hc hNorm
    rw [abs_of_pos hr] at hJ
    exact hJ
  calc
    _ = ∑ z ∈ S, (d z : ℝ) := Finset.sum_congr rfl (fun z hz => (hDivisor z hz).symm)
    _ ≤ ∑ z ∈ T, (d z : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro z _ _
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg haSmall z
    _ = (↑(∑ᶠ z : ℂ, d z) : ℝ) := by
      rw [finsum_eq_sum_of_support_subset _ hSupport]
      simp
    _ ≤ _ := hBound

noncomputable def slabCenter (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I

/-- The central-line unit slab at height t lies in the inner Jensen disk. -/
theorem mem_jensen_disk_of_slab {t : ℝ} {ρ : ℂ} (hRe : ρ.re = 1 / 2)
    (hIm : |ρ.im - t| ≤ 1 / 2) : ρ ∈ closedBall (slabCenter t) (13 / 8 : ℝ) := by
  have hr : (ρ - slabCenter t).re = -(3 / 2 : ℝ) := by
    simp [slabCenter, Complex.sub_re, Complex.mul_re, hRe]
    norm_num
  have hi : (ρ - slabCenter t).im = ρ.im - t := by
    simp [slabCenter, Complex.sub_im, Complex.mul_im]
  have hs := Complex.sq_norm_sub_sq_re (ρ - slabCenter t)
  rw [hr, hi] at hs
  have hh := pow_le_pow_left₀ (abs_nonneg _) hIm 2
  rw [sq_abs] at hh
  have hsquare : ‖ρ - slabCenter t‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
    nlinarith only [hs, hh]
  rw [mem_closedBall, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsquare

/-- All points of the outer disk are strictly in the right half-plane and
away from the pole whenever the center height has absolute value at least 2. -/
theorem disk_re_and_pole_distance {t : ℝ} {z : ℂ} (ht : 2 ≤ |t|)
    (hz : z ∈ closedBall (slabCenter t) (7 / 4 : ℝ)) :
    1 / 4 ≤ z.re ∧ 1 / 4 ≤ ‖z - 1‖ := by
  have hd : ‖z - slabCenter t‖ ≤ (7 / 4 : ℝ) := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hRe : |z.re - 2| ≤ (7 / 4 : ℝ) := by
    have h := Complex.abs_re_le_norm (z - slabCenter t)
    simpa [slabCenter, Complex.sub_re, Complex.mul_re] using h.trans hd
  have hIm : |z.im - t| ≤ (7 / 4 : ℝ) := by
    have h := Complex.abs_im_le_norm (z - slabCenter t)
    simpa [slabCenter, Complex.sub_im, Complex.mul_im] using h.trans hd
  have hTriangle : |t| ≤ |z.im - t| + |z.im| := by
    simpa [abs_sub_comm t z.im, add_comm] using abs_sub_le t z.im 0
  have hImLower : (1 / 4 : ℝ) ≤ |z.im| := by linarith only [hTriangle, ht, hIm]
  exact ⟨by linarith only [(abs_le.mp hRe).1], hImLower.trans
    (by simpa using Complex.abs_im_le_norm (z - 1))⟩

/-- A zeta-growth estimate and a center lower bound imply a multiplicity
bound on each unit slab, with the same outer parameter M for all slabs. -/
theorem slab_count_bound (S : Finset ℂ) (t M c₀ : ℝ) (ht : 2 ≤ |t|)
    (hM : 1 ≤ M) (h₀ : 0 < c₀)
    (hcenter : c₀ ≤ ‖riemannZeta (slabCenter t)‖)
    (hs : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ |ρ.im - t| ≤ 1 / 2)
    (hNorm : ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M) :
    (∑ ρ ∈ S, multiplicity ρ) ≤ Real.log (M / c₀) / Real.log (14 / 13 : ℝ) := by
  have hAn : AnalyticOnNhd ℂ riemannZeta (closedBall (slabCenter t) (7 / 4 : ℝ)) := by
    intro z hz
    have hd := (disk_re_and_pole_distance ht hz).2
    apply analyticOn_riemannZeta
    change z ≠ 1
    intro he
    norm_num [he] at hd
  have hcPos : 0 < ‖riemannZeta (slabCenter t)‖ := h₀.trans_le hcenter
  have hEstimate := sum_multiplicity_le_jensen S (c := slabCenter t)
    (r := (13 / 8 : ℝ)) (R := (7 / 4 : ℝ)) (M := M) (by norm_num) (by norm_num)
    hM hAn (norm_pos_iff.mp hcPos)
    (fun ρ hρ => mem_jensen_disk_of_slab (hs ρ hρ).1 (hs ρ hρ).2)
    (fun z hz => hNorm _ (sphere_subset_closedBall hz))
  have hRatio : (7 / 4 : ℝ) / (13 / 8 : ℝ) = (14 / 13 : ℝ) := by norm_num
  rw [hRatio] at hEstimate
  apply hEstimate.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one hM) hcPos)
    (div_le_div_of_nonneg_left (by linarith) h₀ hcenter)

end PMCentralZeroCount

#print axioms PMCentralZeroCount.sum_multiplicity_le_jensen
#print axioms PMCentralZeroCount.slab_count_bound

namespace PMCentralZeroCount

private noncomputable def dirichletTerm (s : ℂ) (k : ℕ) : ℂ := 1 / ((k : ℂ) + 1) ^ s

private theorem dirichletTerm_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (dirichletTerm s) := by
  have h := (summable_nat_add_iff
    (f := fun k : ℕ => 1 / (k : ℂ) ^ s) 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  change Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem zeta_eq_one_add_shift (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = 1 + ∑' k : ℕ, dirichletTerm s (k + 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, show (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) =
    dirichletTerm s from rfl, (dirichletTerm_summable s hs).tsum_eq_zero_add]
  simp [dirichletTerm]

private theorem dirichletTerm_norm_on_two (s : ℂ) (hs : s.re = 2) (k : ℕ) :
    ‖dirichletTerm s k‖ = (dirichletTerm 2 k).re := by
  let x : ℝ := (k : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hcoe : (k : ℂ) + 1 = x := by dsimp [x]; push_cast; rfl
  unfold dirichletTerm
  rw [hcoe, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hx, hs,
    Real.rpow_two, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have he : (1 : ℂ) / (x : ℂ) ^ 2 = ((1 / x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.ofReal_re]

/-- The Jensen centers on Re s = 2 have a uniform lower bound, obtained
from the absolutely convergent Dirichlet series. -/
theorem zeta_norm_ge_quarter_on_two (s : ℂ) (hs : s.re = 2) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hTwo : 1 < (2 : ℂ).re := by simp
  have hSumm (z : ℂ) (hz : 1 < z.re) : Summable (fun k : ℕ => dirichletTerm z (k + 1)) :=
    (summable_nat_add_iff 1).mpr (dirichletTerm_summable z hz)
  have hNorm : ‖riemannZeta s - 1‖ ≤ (riemannZeta 2).re - 1 := by
    rw [zeta_eq_one_add_shift s hs1, add_sub_cancel_left]
    calc
      _ ≤ ∑' k : ℕ, ‖dirichletTerm s (k + 1)‖ := norm_tsum_le_tsum_norm (hSumm s hs1).norm
      _ = ∑' k : ℕ, (dirichletTerm 2 (k + 1)).re := by
        simp only [dirichletTerm_norm_on_two s hs]
      _ = _ := by
        rw [← Complex.re_tsum (hSumm 2 hTwo), zeta_eq_one_add_shift 2 hTwo, Complex.add_re]
        simp
  have hζ2 : (riemannZeta 2).re ≤ 7 / 4 := by
    rw [riemannZeta_two, show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    have hPi : Real.pi ≤ (16 / 5 : ℝ) := by linarith [Real.pi_lt_d4]
    have hSq := pow_le_pow_left₀ Real.pi_pos.le hPi 2
    norm_num at hSq
    linarith
  have htri : (1 : ℝ) ≤ ‖riemannZeta s‖ + ‖riemannZeta s - 1‖ := by
    simpa only [sub_sub_cancel, norm_one] using norm_sub_le (riemannZeta s) (riemannZeta s - 1)
  linarith only [hζ2, hNorm, htri]

end PMCentralZeroCount

#print axioms PMCentralZeroCount.zeta_norm_ge_quarter_on_two

namespace PMCentralZeroCount

open Metric

private noncomputable def nearestSlab (y : ℝ) : ℤ := ⌊y + 1 / 2⌋

private theorem nearestSlab_dist (y : ℝ) : |y - (nearestSlab y : ℝ)| ≤ 1 / 2 := by
  have hLow := Int.floor_le (y + 1 / 2)
  have hUp := Int.lt_floor_add_one (y + 1 / 2)
  apply abs_le.mpr
  exact ⟨by dsimp [nearestSlab]; linarith only [hLow],
    by dsimp [nearestSlab]; linarith only [hUp]⟩

private theorem nearestSlab_range (n : ℕ) {y : ℝ} (h : |y| ≤ n) :
    nearestSlab y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  obtain ⟨hLow, hUp⟩ := abs_le.mp h
  apply Finset.mem_Icc.mpr
  unfold nearestSlab
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith only [hLow]
  · have hz : ⌊y + 1 / 2⌋ < (n : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith only [hUp])
    omega

private theorem in_slab_center_large {y t : ℝ} (hy : 3 < |y|) (hNear : |y - t| ≤ 1 / 2) :
    2 ≤ |t| := by
  have h := abs_sub_le y t 0
  rw [sub_zero, sub_zero] at h
  linarith only [hy, hNear, h]

/-- Cover a finite set of zeros by a specified set of unit-height slabs. A uniform outer-disk
growth bound supplies one Jensen bound per slab. -/
private theorem count_le_of_slabs (S : Finset ℂ) (n : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ n)
    (J : Finset ℤ) (hMaps : ∀ ρ ∈ S, nearestSlab ρ.im ∈ J)
    (hNorm : ∀ t : ℝ, 2 ≤ |t| → |t| ≤ (n : ℝ) →
      ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M) :
    (∑ ρ ∈ S, multiplicity ρ) ≤
      ((J.card : ℝ) * (Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ))) := by
  classical
  let slab (j : ℤ) := S.filter (fun ρ => nearestSlab ρ.im = j)
  let b := Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ)
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg (by linarith))
    (Real.log_nonneg (by norm_num))
  have hslab (j : ℤ) : (∑ ρ ∈ slab j, multiplicity ρ) ≤ b := by
    rcases (slab j).eq_empty_or_nonempty with he | hn
    · simpa only [he, Finset.sum_empty] using hb
    obtain ⟨ρ₀, hρ₀⟩ := hn
    obtain ⟨hρ₀S, hρj⟩ := Finset.mem_filter.mp hρ₀
    have ht : 2 ≤ |(j : ℝ)| := by
      apply in_slab_center_large (hS ρ₀ hρ₀S).2.1
      simpa only [hρj] using nearestSlab_dist ρ₀.im
    have hj := nearestSlab_range n (hS ρ₀ hρ₀S).2.2
    rw [hρj] at hj
    obtain ⟨hjL, hjU⟩ := Finset.mem_Icc.mp hj
    have htHigh : |(j : ℝ)| ≤ n := by
      apply abs_le.mpr
      exact ⟨by exact_mod_cast hjL, by exact_mod_cast hjU⟩
    have hcenter : (1 / 4 : ℝ) ≤ ‖riemannZeta (slabCenter (j : ℝ))‖ :=
      zeta_norm_ge_quarter_on_two _ (by simp [slabCenter, Complex.mul_re])
    apply slab_count_bound (slab j) (j : ℝ) M (1 / 4) ht hM (by norm_num) hcenter
    · intro ρ hρ
      obtain ⟨hρS, hρj⟩ := Finset.mem_filter.mp hρ
      exact ⟨(hS ρ hρS).1, by simpa only [hρj] using nearestSlab_dist ρ.im⟩
    · exact hNorm _ ht htHigh
  calc
    _ = ∑ j ∈ J, ∑ ρ ∈ slab j, multiplicity ρ :=
      (Finset.sum_fiberwise_of_maps_to hMaps multiplicity).symm
    _ ≤ ∑ _j ∈ J, b := Finset.sum_le_sum (fun j _ => hslab j)
    _ = _ := by simp [b]

/-- Cover the whole central band by the slabs with centers from -n to n. -/
theorem band_count_le_of_disk_bound (S : Finset ℂ) (n : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ n)
    (hNorm : ∀ t : ℝ, 2 ≤ |t| → |t| ≤ (n : ℝ) →
      ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M) :
    (∑ ρ ∈ S, multiplicity ρ) ≤
      ((2 * (n : ℝ) + 1) * (Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ))) := by
  let J := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hcard : (J.card : ℝ) = 2 * (n : ℝ) + 1 := by
    have hNat : J.card = 2 * n + 1 := by
      dsimp [J]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hNat
  have h := count_le_of_slabs S n M hM hS J
    (fun ρ hρ => nearestSlab_range n (hS ρ hρ).2.2) hNorm
  simpa only [hcard] using h

private theorem nearestSlab_add_nat (a : ℝ) (w : ℕ) :
    nearestSlab (a + (w : ℝ)) = nearestSlab a + (w : ℤ) := by
  unfold nearestSlab
  rw [show a + (w : ℝ) + 1 / 2 = (a + 1 / 2) + ((w : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast]

private theorem nearestSlab_sub_nat (a : ℝ) (w : ℕ) :
    nearestSlab (a - (w : ℝ)) = nearestSlab a - (w : ℤ) := by
  unfold nearestSlab
  rw [show a - (w : ℝ) + 1 / 2 = (a + 1 / 2) - (w : ℝ) by ring]
  simpa only [Int.cast_natCast] using Int.floor_sub_intCast (a + 1 / 2) (w : ℤ)

/-- A symmetric height window of width w needs at most 2(w+1) unit slabs. -/
theorem window_count_le_of_disk_bound (S : Finset ℂ) (n w : ℕ) (a M : ℝ) (hM : 1 ≤ M)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ n)
    (hWindow : ∀ ρ ∈ S, a < |ρ.im| ∧ |ρ.im| ≤ a + (w : ℝ))
    (hNorm : ∀ t : ℝ, 2 ≤ |t| → |t| ≤ (n : ℝ) →
      ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M) :
    (∑ ρ ∈ S, multiplicity ρ) ≤
      (2 * ((w : ℝ) + 1)) * (Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ)) := by
  let Jp := Finset.Icc (nearestSlab a) (nearestSlab a + (w : ℤ))
  let Jm := Finset.Icc (nearestSlab (-a) - (w : ℤ)) (nearestSlab (-a))
  let J := Jp ∪ Jm
  have hMono : Monotone nearestSlab := by
    intro x y hxy
    exact Int.floor_mono (by linarith)
  have hMaps (ρ : ℂ) (hρ : ρ ∈ S) : nearestSlab ρ.im ∈ J := by
    obtain ⟨hLo, hHi⟩ := hWindow ρ hρ
    rcases le_or_gt 0 ρ.im with hp | hn
    · rw [abs_of_nonneg hp] at hLo hHi
      apply Finset.mem_union_left Jm
      refine Finset.mem_Icc.mpr ⟨hMono hLo.le, ?_⟩
      rw [← nearestSlab_add_nat]
      exact hMono hHi
    · rw [abs_of_neg hn] at hLo hHi
      apply Finset.mem_union_right Jp
      refine Finset.mem_Icc.mpr ⟨?_, hMono (by linarith only [hLo])⟩
      rw [← nearestSlab_sub_nat]
      exact hMono (by linarith only [hHi])
  have hpCard : Jp.card = w + 1 := by dsimp [Jp]; rw [Int.card_Icc]; omega
  have hmCard : Jm.card = w + 1 := by dsimp [Jm]; rw [Int.card_Icc]; omega
  have hcard : (J.card : ℝ) ≤ 2 * ((w : ℝ) + 1) := by
    have h := Finset.card_union_le Jp Jm
    rw [hpCard, hmCard] at h
    have hh : J.card ≤ 2 * (w + 1) := by exact h.trans_eq (by omega)
    exact_mod_cast hh
  have hb : 0 ≤ Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  exact (count_le_of_slabs S n M hM hS J hMaps hNorm).trans
    (mul_le_mul_of_nonneg_right hcard hb)
/-- A pointwise right-half-plane zeta envelope yields the n log n
multiplicity estimate on the central band. -/
theorem band_count_le_mul_log_of_zeta_envelope (S : Finset ℂ) (n : ℕ) (hn : 3 ≤ n)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ n)
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    (∑ ρ ∈ S, multiplicity ρ) ≤
      (18 / Real.log (14 / 13 : ℝ)) * (n : ℝ) * Real.log n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  let M : ℝ := 8 * ((n : ℝ) + 4)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hD : ∀ t : ℝ, 2 ≤ |t| → |t| ≤ (n : ℝ) →
      ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M := by
    intro t ht htn z hz
    obtain ⟨hRe, hPole⟩ := disk_re_and_pole_distance ht hz
    have hc : ‖slabCenter t‖ ≤ 2 + |t| := by
      unfold slabCenter
      simpa [norm_mul, Complex.norm_real] using norm_add_le (2 : ℂ) ((t : ℂ) * Complex.I)
    have hzDist : ‖z - slabCenter t‖ ≤ (7 / 4 : ℝ) := by
      simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzN : ‖z‖ ≤ (n : ℝ) + 4 := by
      have hsum := norm_add_le (z - slabCenter t) (slabCenter t)
      rw [sub_add_cancel] at hsum
      linarith only [hsum, hzDist, hc, htn]
    exact (hEnvelope z hRe hPole).trans (mul_le_mul_of_nonneg_left hzN (by norm_num))
  have hEstimate := band_count_le_of_disk_bound S n M hM hS hD
  have hpos : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hMN : M / (1 / 4 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hFour : (32 : ℝ) ≤ (n : ℝ) ^ 4 :=
      (by norm_num : (32 : ℝ) ≤ 3 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hnr 4)
    have hTwo : (n : ℝ) + 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      _ = 32 * ((n : ℝ) + 4) := by unfold M; ring
      _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
        mul_le_mul hFour hTwo (by positivity) (by positivity)
      _ = _ := by ring
  have hlogM : Real.log (M / (1 / 4 : ℝ)) ≤ 6 * Real.log (n : ℝ) := by
    have hp : 0 < M := zero_lt_one.trans_le hM
    have ht := Real.log_le_log (div_pos hp (by norm_num : (0 : ℝ) < 1 / 4)) hMN
    simpa [Real.log_pow] using ht
  calc
    _ ≤ (2 * (n : ℝ) + 1) * (Real.log (M / (1 / 4 : ℝ)) / Real.log (14 / 13 : ℝ)) := hEstimate
    _ ≤ (2 * (n : ℝ) + 1) * (6 * Real.log (n : ℝ) / Real.log (14 / 13 : ℝ)) := by
      gcongr
    _ ≤ (3 * (n : ℝ)) * (6 * Real.log (n : ℝ) / Real.log (14 / 13 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (mul_nonneg (by norm_num) hlog) hpos.le)
    _ = _ := by ring

end PMCentralZeroCount

#print axioms PMCentralZeroCount.band_count_le_mul_log_of_zeta_envelope

namespace PMCentralZeroCount

/-- Transfer the polynomial bound for the pole-subtracted function into the
zeta bound on the outer disks. -/
theorem zeta_envelope_of_pole_removed
    (hRemoved : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      ‖(z - 1) * riemannZeta z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re)
    (z : ℂ) (hRe : 1 / 4 ≤ z.re) (hPole : 1 / 4 ≤ ‖z - 1‖) :
    ‖riemannZeta z‖ ≤ 8 * ‖z‖ := by
  have hRePos : 0 < z.re := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hRe
  have hPolePos : 0 < ‖z - 1‖ := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hPole
  have hz1 : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hPolePos)
  have hNorm := hRemoved z hRePos hz1
  rw [norm_mul] at hNorm
  have ha : ‖z‖ ≤ 4 * (‖z‖ * ‖z - 1‖) := by
    have h := mul_le_mul_of_nonneg_left hPole (norm_nonneg z)
    linarith only [h]
  have hb : ‖z‖ * ‖z - 1‖ / z.re ≤ 4 * (‖z‖ * ‖z - 1‖) := by
    exact (div_le_iff₀ hRePos).mpr (by
      have h := mul_le_mul_of_nonneg_left hRe (mul_nonneg (norm_nonneg z) (norm_nonneg (z - 1)))
      linarith only [h])
  have hmul : ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z - 1‖ * (8 * ‖z‖) := by
    calc
      _ ≤ 8 * (‖z‖ * ‖z - 1‖) := by linarith only [hNorm, ha, hb]
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left hPolePos).mp hmul

end PMCentralZeroCount

#print axioms PMCentralZeroCount.zeta_envelope_of_pole_removed

namespace PMCentralZeroCount

open Metric

theorem window_count_le_mul_log_of_zeta_envelope (S : Finset ℂ) (n w : ℕ) (a : ℝ)
    (hn : 3 ≤ n)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧ |ρ.im| ≤ n)
    (hWindow : ∀ ρ ∈ S, a < |ρ.im| ∧ |ρ.im| ≤ a + (w : ℝ))
    (hEnvelope : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 / 4 ≤ ‖z - 1‖ → ‖riemannZeta z‖ ≤ 8 * ‖z‖) :
    (∑ ρ ∈ S, multiplicity ρ) ≤
      (12 / Real.log (14 / 13 : ℝ)) * ((w : ℝ) + 1) * Real.log n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let M : ℝ := 8 * ((n : ℝ) + 4)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hD : ∀ t : ℝ, 2 ≤ |t| → |t| ≤ (n : ℝ) →
      ∀ z ∈ closedBall (slabCenter t) (7 / 4 : ℝ), ‖riemannZeta z‖ ≤ M := by
    intro t ht htn z hz
    obtain ⟨hRe, hPole⟩ := disk_re_and_pole_distance ht hz
    have hc : ‖slabCenter t‖ ≤ 2 + |t| := by
      unfold slabCenter
      simpa [norm_mul, Complex.norm_real] using norm_add_le (2 : ℂ) ((t : ℂ) * Complex.I)
    have hzDist : ‖z - slabCenter t‖ ≤ (7 / 4 : ℝ) := by
      simpa only [mem_closedBall, dist_eq_norm] using hz
    have hsum := norm_add_le (z - slabCenter t) (slabCenter t)
    rw [sub_add_cancel] at hsum
    have hzN : ‖z‖ ≤ (n : ℝ) + 4 := by linarith only [hsum, hzDist, hc, htn]
    exact (hEnvelope z hRe hPole).trans (mul_le_mul_of_nonneg_left hzN (by norm_num))
  have hMN : M / (1 / 4 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hFour : (32 : ℝ) ≤ (n : ℝ) ^ 4 :=
      (by norm_num : (32 : ℝ) ≤ 3 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hnr 4)
    have hTwo : (n : ℝ) + 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      _ = 32 * ((n : ℝ) + 4) := by unfold M; ring
      _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
        mul_le_mul hFour hTwo (by positivity) (by positivity)
      _ = _ := by ring
  have hlogM : Real.log (M / (1 / 4 : ℝ)) ≤ 6 * Real.log (n : ℝ) := by
    have hp : 0 < M := zero_lt_one.trans_le hM
    have ht := Real.log_le_log (div_pos hp (by norm_num : (0 : ℝ) < 1 / 4)) hMN
    simpa [Real.log_pow] using ht
  calc
    _ ≤ (2 * ((w : ℝ) + 1)) * (Real.log (M / (1 / 4 : ℝ)) /
          Real.log (14 / 13 : ℝ)) := window_count_le_of_disk_bound S n w a M hM hS hWindow hD
    _ ≤ (2 * ((w : ℝ) + 1)) * (6 * Real.log (n : ℝ) / Real.log (14 / 13 : ℝ)) := by
      gcongr
    _ = _ := by ring

end PMCentralZeroCount

#print axioms PMCentralZeroCount.window_count_le_mul_log_of_zeta_envelope
