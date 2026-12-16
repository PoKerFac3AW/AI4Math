import BlueLogLift
import BlueShortTranslate
import BlueGmTruncation
open Finset MeasureTheory BlueTranslateL2 BlueTruePrimitive BlueLogLift BlueGmTruncation
open BlueSmoothLocal BlueLogEdges
namespace BlueLiftBounds
noncomputable section
set_option maxHeartbeats 1200000
def wavePacket (s : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) (y : ℝ) :=
  ∑ n ∈ s, wave (2^j) (2^m) y (rho γ n)

def ext (F : ℝ → ℂ) (X y : ℝ) := F (max (X/4) y)
lemma cont (F : ℝ → ℂ) (X : ℝ) (hx : 0 < X) (hf : ∀ t, 0 < t → ContinuousAt F t) :
    Continuous (ext F X) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (hf _ (lt_of_lt_of_le (by linarith : 0 < X/4) (le_max_left _ y))).comp
    (show ContinuousAt (fun t => max (X/4) t) y by fun_prop)

lemma eq (F : ℝ → ℂ) (X : ℝ) (hx : 0 < X) :
    energy (ext F X) (X/2) (2*X) = energy F (X/2) (2*X) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [ext,max_eq_right (by linarith [ht.1] : X/4 ≤ t)]

lemma bounds (F G : ℝ → ℂ) (X h : ℝ) (hx : 0 < X) (hh : 0 ≤ h) (hu : h ≤ X/2)
    (hd : ∀ y, 0 < y → HasDerivAt F (G y) y)
    (hg : ∀ y, 0 < y → ContinuousAt G y) :
    energy (fun y => F y-F (y-h)) X (2*X) ≤
      min (h^2 * energy G (X/2) (2*X)) (4 * energy F (X/2) (2*X)) := by
  have hf := cont F X hx (fun t ht => (hd t ht).continuousAt)
  have he : energy (fun y => F y-F (y-h)) X (2*X) =
      energy (fun y => ext F X y-ext F X (y-h)) X (2*X) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [ext,max_eq_right (by linarith [ht.1] : X/4 ≤ t),
      max_eq_right (by linarith [ht.1] : X/4 ≤ t-h)]
  have de (y : ℝ) (hy : X/4 < y) : HasDerivAt (ext F X) (ext G X y) y := by
    rw [ext, max_eq_right hy.le]
    apply (hd y (by linarith)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with t ht
    exact congrArg F (max_eq_right (le_of_lt ht))
  rw [he, ← eq G X hx, ← eq F X hx]
  exact le_min (BlueShortTranslate.translate _ _ X hx de (cont G X hx hg) hf h hh hu)
    (BlueShortTranslate.crude _ X hx hf h hh hu)

lemma packet_eq (s : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) :
    wavePacket s γ j m =
      fun y => lift s (damp (fun n => (rho γ n)⁻¹) γ (delta (2^j))) γ y -
        lift s (damp (fun n => (rho γ n)⁻¹) γ (delta (2^j))) γ (y-(2:ℝ)^m) := by
  funext y
  unfold wavePacket lift
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  simp only [wave, damp, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma main (s : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) (hm : m < j) :
    energy (wavePacket s γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      min (((2:ℝ)^m)^2 * energy (slope s (damp (fun _ => 1) γ (delta (2^j))) γ) ((2:ℝ)^j/2) (2*(2:ℝ)^j))
        (4 * energy (lift s (damp (fun n => (rho γ n)⁻¹) γ (delta (2^j))) γ) ((2:ℝ)^j/2) (2*(2:ℝ)^j)) := by
  rw [packet_eq]
  apply bounds _ _ _ _ (by positivity) (by positivity)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hm
  · apply derivative
    intro n _
    simp only [damp,one_mul]
    rw [mul_right_comm,inv_mul_cancel₀ (rho_ne γ n),one_mul]
  · intro y hy
    let a := damp (fun _ => 1) γ (delta (2^j))
    exact (derivative s a (fun n => a n * rho γ n) γ (fun _ _ => rfl) y hy).continuousAt.div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hy.ne')
end
end BlueLiftBounds
#print axioms BlueLiftBounds.main
