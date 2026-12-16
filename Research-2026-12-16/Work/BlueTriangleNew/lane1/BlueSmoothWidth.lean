import BlueSmoothTarget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma chord_lower (d : ℝ) : 4*distToInt d ≤ ‖1-e d‖ := by
  let z := d - round d
  have hz : |z| ≤ 1/2 := distToInt_le_half d
  have sp : |Real.pi*z| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have a := Real.mul_abs_le_abs_sin sp
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at a
  have he : e d = Complex.exp (Complex.I * ↑(2*Real.pi*z:ℝ)) := by
    have f : e d = e z := by rw [← e_add_int z (round d)];simp [z]
    rw [f,e];push_cast;ring_nf
  rw [norm_sub_rev,he,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*z/2 = Real.pi*z by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|z| ≤ _
  linarith

def repeats (N : ℕ) := 2*Nat.clog 2 N
def span (N L : ℕ) := cutoffH L / repeats N

theorem choose_smoothing (N L : ℕ) (hn : 3 ≤ N) (a : admissible N L)
    (hlarge : 48*(1+Real.log N)^3 ≤ N) (hlog : 2 ≤ Real.log N) :
    0 < span N L ∧ span N L ≤ N ∧ N^2 ≤ 2^(repeats N) ∧
      repeats N * span N L ≤ cutoffH L ∧ 5*cutoffH L+1 ≤ N ∧
      (N:ℝ) ≤ 48*(1+Real.log N)^3*span N L := by
  let u := 1+Real.log N
  have hu : 3 ≤ u := by unfold u;linarith
  have hs : 9 ≤ u^2 := by nlinarith
  have hp : 0 < u := by linarith
  have ht : (N:ℝ) ≤ 2*u^2*cutoffH L := by
    have y := a.2.1
    unfold u
    by_cases t : L = 0
    · subst L; norm_num at y; change 48*u^3 ≤ N at hlarge;change (N:ℝ) ≤ 4*u^2 at y; nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
    · rw [cutoffH,ite_eq_right t]; push_cast;linarith
  have hpow : N^2 ≤ 2^(repeats N) := by
    rw [repeats,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) N) _
  have hl : 0 < repeats N := by
    by_contra! v
    rw [show repeats N=0 by omega,pow_zero] at hpow
    nlinarith
  have hc : (repeats N:ℝ) ≤ 12*u := by
    unfold repeats u
    push_cast;linarith [layers N (by omega)]
  have x : 5*cutoffH L+1 ≤ N := by
    have w : 5*(cutoffH L:ℝ) < N := by
      have y : u^2*cutoffH L ≤ N := a.1
      have n : 0 < (N:ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (cutoffH L))]
    exact_mod_cast w
  have ux : repeats N ≤ cutoffH L := by
    have b : 2*u^2*repeats N ≤ 2*u^2*cutoffH L := by
      change 48*u^3 ≤ N at hlarge
      linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg u),show 0 ≤ u^3 by positivity]
    exact_mod_cast le_of_mul_le_mul_left b (by positivity)
  have fj := (floor_interval (cutoffH L) (repeats N) hl).2
  have hj : 1 ≤ span N L := (Nat.le_div_iff_mul_le hl).mpr (by simpa)
  refine ⟨hj,(Nat.div_le_self _ _).trans (by omega),hpow,Nat.mul_div_le _ _,x,?_⟩
  have g : (cutoffH L:ℝ) ≤ 2*(span N L:ℝ)*repeats N := by
    rw [← div_le_iff₀ (by positivity : (0:ℝ)<repeats N)]
    change (cutoffH L:ℝ) / repeats N < (span N L:ℝ)+1 at fj
    linarith [show (1:ℝ) ≤ span N L by exact_mod_cast hj]
  change (N:ℝ) ≤ 48*u^3*span N L
  have b := g.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg u)]

theorem rem_width (N L : ℕ) (hn : 3 ≤ N) (a : admissible N L)
    (hlarge : 48*(1+Real.log N)^3 ≤ N) (hlog : 2 ≤ Real.log N)
    (p r : Fr) (h : ¬ distant (span N L) p r) :
    distToInt (gapC p r) < 48*(1+Real.log N)^3/N := by
  obtain ⟨hz,_,_,_,_,hb⟩ := choose_smoothing N L hn a hlarge hlog
  have hc := mul_le_mul_of_nonneg_left (chord_lower (gapC p r)) (Nat.cast_nonneg (α:=ℝ) (span N L))
  unfold distant at h
  have g : distToInt (gapC p r) * span N L < 1 := by linarith
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<N)]
  apply (mul_le_mul_of_nonneg_left hb (distToInt_nonneg _)).trans_lt
  have b : 0 < 48*(1+Real.log N)^3 := by
    have : 0 < 1+Real.log N := by linarith
    positivity
  linarith [mul_lt_mul_of_pos_right g b]
end
end BlueMobius
#print axioms BlueMobius.choose_smoothing
#print axioms BlueMobius.rem_width