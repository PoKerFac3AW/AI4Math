import BlueStrip
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
theorem rectangle_cond (N X Q h M : ℕ) (C : ℝ) (hn : 3 ≤ N) (hq : 1 ≤ Q)
    (hqh : Q ≤ h) (hh : h ≤ N) (hs : Q^3 ≤ N*h) (hx : 2*h+1 ≤ X)
    (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C) :
    |rectangle N X Q h M| ≤ (384*C+1960*Real.exp 6)*N*h*Real.log N := by
  let u := 1+Real.log N
  have hl := log_lower N (by omega)
  have hu : 1 ≤ u := by unfold u; linarith
  have hp : 0 < u := by linarith
  have hqN := hqh.trans hh
  let B := cut X Q h (trueCoeff N)
  have pb : power2 B M ≤ 392 * Real.exp 6 * N * h := by
    apply (power_mono _ hm).trans
    have p := model_power N X h Q (trueCoeff N) (49 * Real.exp 6) (by positivity)
      ⟨hq,hqh,hs,prefix_spectrum N Q hqN⟩
    unfold B
    linarith
  have pa : power2 (rawClipped X h) M ≤ 128*C*u^2*N*h := by
    have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
    rw [min_eq_left hh] at j
    apply (power_mono _ hm).trans
    have p := haar_step N X h
    have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
    unfold u
    linarith
  have v : |cv B B M| ≤ 392 * Real.exp 6 * N * h := by
    linarith [cv_young B B M 1 (by norm_num)]
  have w : |cv (rawClipped X h) B M| ≤ (64*C+196*Real.exp 6)*N*h*u := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
    apply (cv_young _ _ M u hp.le).trans
    apply (add_le_add pa (mul_le_mul_of_nonneg_left pb (sq_nonneg u))).trans
    exact le_of_eq (by ring)
  rw [rectangle_identity N X Q h M (by omega) hqN hx hm]
  apply ((abs_sub _ _).trans (add_le_add w v)).trans
  have b : u ≤ 3*Real.log N := by unfold u; linarith
  have b' : 1 ≤ 2*Real.log N := by linarith
  have nx : 0 ≤ Real.log N := by linarith
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (64*C+196*Real.exp 6)*N*h),
    mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ 392*Real.exp 6*N*h),
    show 0 ≤ C*N*h*Real.log N by positivity,show 0 ≤ Real.exp 6*N*h*Real.log N by positivity]
end
end BlueMobius
#print axioms BlueMobius.rectangle_cond