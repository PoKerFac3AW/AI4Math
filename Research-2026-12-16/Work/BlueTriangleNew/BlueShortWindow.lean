import BlueLittlewoodWindows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter
namespace BlueShortWindow
noncomputable section
set_option maxHeartbeats 800000

open BlueLittlewoodWindows

theorem short_windows (h : ℝ) (hq : 0 < h) (hle : h ≤ 1) (C : ℝ → ℝ)
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |C T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
       c * (2:ℝ)^t * (t:ℝ) ≤ C ((2:ℝ)^t) - C (3 * (2:ℝ)^t/4) ∧
       ∀ u : ℝ, (2:ℝ)^t/2 ≤ u → u ≤ (2:ℝ)^t → c*(t:ℝ) ≤ C (u-h) - C (u-2*h) := by
  obtain ⟨A, T₁, he⟩ := herr
  let a : ℝ := 1 / (2 * Real.pi)
  let B : ℝ := 2 * Real.pi * Real.exp 1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < B := by unfold B; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨h*a * Real.log 2 / 16, by positivity, ?_⟩
  have ht : Tendsto (fun t : ℕ => (2:ℝ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hall : Tendsto (fun t : ℕ => (2:ℝ)^t/4) atTop atTop :=
    ht.atTop_div_const (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp ht
  have hll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hall)
  filter_upwards [ht.eventually (eventually_ge_atTop 8),
    hall.eventually (eventually_ge_atTop T₁),
    hlog.eventually (eventually_ge_atTop (2 * Real.log (4 * B))),
    hll.eventually (eventually_ge_atTop (16 * |A| / (a*h) + 1))] with t h8 h₁ h₂ h₃
  let T : ℝ := (2:ℝ)^t
  let L : ℝ := Real.log T
  change 8 ≤ T at h8
  change T₁ ≤ T/4 at h₁
  change 2 * Real.log (4 * B) ≤ L at h₂
  change 16 * |A| / (a*h) + 1 ≤ Real.log (Real.log (T/4)) at h₃
  have ht0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlt : L = (t:ℝ) * Real.log 2 := Real.log_pow _ _
  have bound (v : ℝ) (hv : T/4 ≤ v) (hv' : v ≤ T) :
      |C v - main v| ≤ a*h * L / 16 := by
    have hp : 0 < v := by linarith
    have hn : 0 < Real.log (T/4) := Real.log_pos (by linarith)
    have hlg := Real.log_le_log (by linarith : 0 < T/4) hv
    have hllg := h₃.trans (Real.log_le_log hn hlg)
    have hllp : 0 < Real.log (Real.log v) := by
      have hpos : 0 ≤ 16 * |A| / (a*h) := by positivity
      linarith
    have hdup : 16 * |A| ≤ (a*h) * Real.log (Real.log v) := by
      have h' : 16 * |A| / (a*h) ≤ Real.log (Real.log v) := by linarith
      rwa [div_le_iff₀ (mul_pos ha hq), mul_comm (Real.log _)] at h'
    have hlogv : Real.log v ≤ L := Real.log_le_log hp hv'
    apply (he v (h₁.trans hv)).trans
    calc
      _ ≤ |A| * (L / Real.log (Real.log v)) :=
         (mul_le_mul_of_nonneg_right (le_abs_self A)
            (div_nonneg (hn.le.trans hlg) hllp.le)).trans
           (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogv hllp.le)
             (abs_nonneg A))
      _ ≤ a*h * L / 16 := by
        rw [← mul_div_assoc, div_le_iff₀ hllp]
        linarith [mul_le_mul_of_nonneg_right hdup hL.le]
  have incr (u v : ℝ) (hu : T/4 ≤ u) (hv : v ≤ T) (hh : h ≤ v-u) :
      a * L / 4 * (v-u) ≤ C v - C u := by
    have hpos : 0 < u := by linarith
    have hlogu : L/2 ≤ Real.log (u/B) := by
      have heq : Real.log (T/(4*B)) = L - Real.log (4*B) :=
        Real.log_div ht0.ne' (by positivity)
      have hcomp : T / (4*B) ≤ u/B := by
        rw [show T / (4*B) = T/4/B by ring]
        exact div_le_div_of_nonneg_right hu hb.le
      exact le_trans (by linarith : L/2 ≤ Real.log (T/(4*B)))
        (Real.log_le_log (by positivity) hcomp)
    have hloguv : Real.log (u/B) ≤ Real.log (v/B) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hb.le)
    have hmain : a * (v-u) * (L/2) ≤ main v - main u := by
      have hstep := mul_le_mul_of_nonneg_left hlogu
        (mul_nonneg ha.le (by linarith : 0 ≤ v-u))
      have hmono := mul_le_mul_of_nonneg_left hloguv
        (mul_nonneg ha.le (by linarith : 0 ≤ v))
      have hid (x : ℝ) : main x = a*x*Real.log (x/B) := by unfold main a B; ring
      rw [hid, hid]
      linarith
    have hu' := (abs_le.mp (bound u hu (by linarith))).2
    have hv' := (abs_le.mp (bound v (by linarith) hv)).1
    linarith [mul_le_mul_of_nonneg_left hh (mul_pos ha hL).le, mul_pos (mul_pos ha hL) hq]
  constructor
  · have hs := incr (3*T/4) T (by linarith) le_rfl (by linarith)
    rw [hlt] at hs
    change h*a * Real.log 2 / 16 * T * (t:ℝ) ≤ C T - C (3*T/4)
    linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ a * Real.log 2 * T * (t:ℝ) by positivity)]
  · intro u hu hv
    change T/2 ≤ u at hu
    change u ≤ T at hv
    have hs := incr (u-2*h) (u-h) (by linarith) (by linarith) (by linarith)
    have hpos := mul_pos (mul_pos ha hL) hq
    rw [hlt] at hs hpos
    linarith

#print axioms short_windows
end
end BlueShortWindow

