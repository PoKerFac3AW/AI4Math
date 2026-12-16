import BlueShortWindow
import BlueActualZeroBudget
open BlueLittlewoodWindows BlueShortWindow BlueActualZeroBudget Filter Finset
namespace BlueMidShell
noncomputable section
set_option maxHeartbeats 1000000

def k : ℝ := Real.sin (Real.log 2 / 4)^2 / 4

theorem k_pos : 0 < k := by
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.log 2/4 from
    div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (by linarith [Real.pi_gt_three, Real.log_two_lt_d9])
  unfold k
  positivity

def pulse (w d : ℝ) : ℝ :=
  if 1/4 ≤ d ∧ d ≤ 1/2 then (1-d) * Real.sin (w*d)^2 else 0

theorem pulse_nonneg (w d : ℝ) : 0 ≤ pulse w d := by
  unfold pulse
  split_ifs with h
  · exact mul_nonneg (by linarith [h.2]) (by positivity)
  · exact le_rfl

theorem pair_lower (w d : ℝ) (hd : 1/4 ≤ d ∧ d ≤ 1/2) :
    k ≤ pulse w d + pulse (w+Real.log 2) d := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.log 2 / 4 by linarith)
    (by linarith [Real.pi_gt_three, Real.log_two_lt_d9])
  have hm : Real.sin (Real.log 2/4) ≤ Real.sin (d * Real.log 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
      (by nlinarith [hd.2, Real.log_two_lt_d9, Real.pi_gt_three])
      (by nlinarith [hd.1])
  let u := w*d
  let v := (w+Real.log 2)*d
  rw [show d * Real.log 2 = v-u by unfold v u; ring, Real.sin_sub] at hm
  have ha : Real.sin v * Real.cos u ≤ |Real.sin v| := by
    exact le_trans (le_abs_self _) (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hb : -(Real.cos v * Real.sin u) ≤ |Real.sin u| := by
    exact le_trans (neg_le_abs _) (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsq := pow_le_pow_left₀ hsin.le
    (show Real.sin (Real.log 2/4) ≤ |Real.sin v| + |Real.sin u| by linarith) 2
  have ht : Real.sin (Real.log 2/4)^2 ≤ 2 * (Real.sin u^2 + Real.sin v^2) := by
    nlinarith [sq_nonneg (|Real.sin v| - |Real.sin u|), sq_abs (Real.sin v), sq_abs (Real.sin u)]
  unfold k pulse
  rw [ite_eq_left hd, ite_eq_left hd, ← mul_add]
  exact le_trans (by linarith : Real.sin (Real.log 2/4)^2 / 4 ≤
    (1:ℝ)/2 * (Real.sin u^2 + Real.sin v^2))
    (mul_le_mul_of_nonneg_right (by linarith [hd.2]) (by positivity))

def shell (T : ℝ) := zeros T \ zeros (T/2)

def mass (T w : ℝ) : ℝ :=
  ∑ i ∈ shell T, ∑ j ∈ shell T, mult i * mult j * pulse w (i.im - j.im)

theorem zmono (u v : ℝ) (h : u ≤ v) : zeros u ⊆ zeros v := by
  intro ρ hρ
  obtain ⟨h0,h1,h2,h3,h4⟩ := mem_zeros.mp hρ
  exact mem_zeros.mpr ⟨h0,h1,h2,h3.trans h,h4⟩

theorem count_sub {u v : ℝ} (h : u ≤ v) :
    count v - count u = ∑ i ∈ zeros v \ zeros u, mult i := by
  rw [count_eq, count_eq]
  exact (sum_sdiff_eq_sub (zmono _ _ h)).symm

theorem fixed_shell (T w B : ℝ) (hT : 8 ≤ T)
    (hw : ∀ u : ℝ, T/2 ≤ u → u ≤ T → B ≤ count (u-1/4) - count (u-2*(1/4))) :
    (count T - count (3*T/4)) * (B*k) ≤ mass T w + mass T (w+Real.log 2) := by
  classical
  have hm (i : ℂ) : 0 ≤ mult i := by unfold mult; positivity
  have hn (i j : ℂ) : 0 ≤ mult i * mult j * pulse w (i.im-j.im)
      + mult i * mult j * pulse (w+Real.log 2) (i.im-j.im) :=
    add_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (pulse_nonneg _ _))
      (mul_nonneg (mul_nonneg (hm i) (hm j)) (pulse_nonneg _ _))
  unfold mass
  rw [count_sub (by linarith : 3*T/4 ≤ T), sum_mul, ← sum_add_distrib]
  have hsub : zeros T \ zeros (3*T/4) ⊆ shell T := by
    intro ρ hρ
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hρ
    exact mem_sdiff.mpr ⟨hin, fun h => hout (zmono _ _ (by linarith : T/2 ≤ 3*T/4) h)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => by rw [← sum_add_distrib]; exact sum_nonneg fun j _ => hn i j))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi1,hi2⟩ := mem_sdiff.mp hi
  obtain ⟨h0,h1,h2,h3,h4⟩ := mem_zeros.mp hi1
  have hlow : 3*T/4 ≤ i.im := le_of_not_ge fun h => hi2 (mem_zeros.mpr ⟨h0,h1,h2,h,h4⟩)
  have hB := hw i.im (by linarith) h3
  rw [count_sub (by linarith : i.im-2*(1/4) ≤ i.im-1/4)] at hB
  have hs : zeros (i.im-1/4) \ zeros (i.im-2*(1/4)) ⊆ shell T := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨zmono _ _ (by linarith : i.im-1/4 ≤ T) hj1,
      fun h => hj2 (zmono _ _ (by linarith : T/2 ≤ i.im-2*(1/4)) h)⟩
  rw [← sum_add_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_right hB k_pos.le) (hm i)) ?_
  rw [sum_mul, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hn i j))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
  obtain ⟨g0,g1,g2,g3,g4⟩ := mem_zeros.mp hj1
  have gj : i.im-2*(1/4) ≤ j.im := le_of_not_ge fun h => hj2 (mem_zeros.mpr ⟨g0,g1,g2,h,g4⟩)
  rw [← mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pair_lower w _ (by constructor <;> linarith))
    (mul_nonneg (hm i) (hm j))

theorem uniform_pair_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ w : ℝ,
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ mass ((2:ℝ)^t) w + mass ((2:ℝ)^t) (w+Real.log 2) := by
  obtain ⟨c,hc,hw⟩ := short_windows (1/4) (by norm_num) (by norm_num) count herr
  have hk := k_pos
  refine ⟨c^2*k, by positivity, ?_⟩
  have ht : Tendsto (fun t : ℕ => (2:ℝ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hw, ht.eventually (eventually_ge_atTop 8)] with t h h8
  intro w
  refine le_trans ?_ (fixed_shell _ w (c*t) h8 h.2)
  calc
    _ = c * (2:ℝ)^t * (t:ℝ) * (c*t*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.1 (by positivity)

#print axioms pair_lower
#print axioms fixed_shell
#print axioms uniform_pair_of_error
end
end BlueMidShell

