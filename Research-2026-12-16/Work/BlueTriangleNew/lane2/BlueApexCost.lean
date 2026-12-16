import BlueApex
open Finset TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def HasNon (E : ℝ) := ∀ N X h : ℕ, 16 ≤ N →
  power2 (clipH (nonprimeTop N) X h) N ≤ E*N*h

lemma focus_energy (N X h : ℕ) (C E : ℝ) (hn : 16 ≤ N) (hh : h^2 ≤ N) (hp : 0 < h)
    (hx : 2*h ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) (he : HasNon E) :
    power2 (focus N X h) N ≤ (2*E+2064+18432*C)*N*h := by
  have u : power2 (focus N X h) N ≤ 2*power2 (clipH (nonprimeTop N) X h) N +
      2*power2 (clipH (shellΛ N) X h) N := by
    unfold power2
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [focus_exact N X h i (Nat.le_of_lt_succ (mem_range.mp hi)) hx]
    nlinarith [sq_nonneg (clipH (nonprimeTop N) X h i + clipH (shellΛ N) X h i)]
  linarith [he N X h hn,shell_energy N X h C hn hh hp hx hc s]

lemma tail_energy (N X h P : ℕ) (C : ℝ) (hn : 16 ≤ N) (hh : h^2 ≤ N) (hp : 1 ≤ P)
    (hph : P ≤ h) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (packSum N X h (Ioc P N)) N ≤
      (2304*C+3136*Real.exp 6)*N*h*(Real.log N)^2 := by
  have hhn : h ≤ N := by nlinarith
  have e : power2 (rawClipped X h) N ≤ 128*C*(1+Real.log N)^2*N*h := by
    have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
    rw [min_eq_left hhn] at j
    have p := haar_step N X h
    have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
    linarith
  have q := prefix_power N X P h hp ((Nat.pow_le_pow_left hph 2).trans hh)
  have u : power2 (packSum N X h (Ioc P N)) N ≤
      2*power2 (rawClipped X h) N + 2*power2 (cut X P h (trueCoeff N)) N := by
    unfold power2
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [pack_mid _ _ _ _ _ (hph.trans hhn), raw_exact_packets N X h i (by omega) hx
      (Nat.le_of_lt_succ (mem_range.mp hi)),prefix_sum]
    nlinarith [sq_nonneg (cut X N h (trueCoeff N) i + cut X P h (trueCoeff N) i)]
  have l := log_lower N (by omega)
  have v := pow_le_pow_left₀ (show 0 ≤ 1+Real.log N by linarith)
    (show 1+Real.log N ≤ 3*Real.log N by linarith) 2
  have w : (P:ℝ) ≤ 4*h*(Real.log N)^2 := by
    have y : 1 ≤ 4*(Real.log N)^2 := by nlinarith
    linarith [(Nat.cast_le.mpr hph : (P:ℝ) ≤ h),mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) h)]
  linarith [mul_le_mul_of_nonneg_right v (show 0 ≤ C*N*h by positivity),
    mul_le_mul_of_nonneg_left w (show 0 ≤ Real.exp 6*N by positivity)]

def apexCost (C E : ℝ) := 2*E+2064+20736*C+3136*Real.exp 6

theorem apex_cost (N X M h P Q T G : ℕ) (C E : ℝ) (hn : 16 ≤ N) (hh : h^2 ≤ N)
    (hp : 1 ≤ P) (hph : P ≤ h) (hq : Q ≤ N/2) (ht : T ≤ N/2)
    (hm : M ≤ N) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) (he : HasNon E) :
    |pruned N X M h P Q T G - restCross N X M h P Q T G| ≤ apexCost C E*N*h*Real.log N := by
  have hpn : P ≤ N/2 := by
    have : 2*h ≤ N := by nlinarith
    omega
  have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
  rw [apex_split _ _ _ _ _ _ _ _ hpn hq ht hm (by omega),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),cv_swap]
  apply le_of_mul_le_mul_left _ l
  have y := cv_young (packSum N X h (Ioc P N)) (focus N X h) M (Real.log N) l.le
  have b := (power_mono _ hm).trans (focus_energy N X h C E hn hh (by omega) (by omega) hc s he)
  have a := (power_mono _ hm).trans (tail_energy N X h P C hn hh hp hph hx hc s)
  unfold apexCost
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (Real.log N))]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.apex_cost
