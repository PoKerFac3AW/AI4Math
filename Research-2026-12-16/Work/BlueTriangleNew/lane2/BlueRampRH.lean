import BlueRampPower
open Finset TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def HasRampLoss (E : ℝ) := ∀ N X h : ℕ, 16 ≤ N →
  power2 (clipH (rampLoss N) X h) N ≤ E*N*h

lemma ramp_focus_energy (N X h : ℕ) (C E : ℝ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2) (hp : 0 < h)
    (hx : 2*h ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) (he : HasRampLoss E) :
    power2 (rampFocus N X h) N ≤ (2*E+8192+18432*C)*N*h := by
  have u : power2 (rampFocus N X h) N ≤ 2*power2 (clipH (rampLoss N) X h) N +
      2*power2 (clipH (rampΛ N) X h) N := by
    unfold power2
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [ramp_focus_exact N X h i (Nat.le_of_lt_succ (mem_range.mp hi)) hx]
    nlinarith [sq_nonneg (clipH (rampLoss N) X h i + clipH (rampΛ N) X h i)]
  linarith [he N X h hn,ramp_energy N X h C hn hh hp hx hc s]

lemma cube_half (N h : ℕ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2) : 2*h ≤ N := by
  by_contra! t
  have a := Nat.pow_lt_pow_left t (by decide : 3≠0)
  linarith [Nat.mul_le_mul_right (N^2) (show 8 ≤ N by omega)]

lemma ramp_tail_energy (N X h P : ℕ) (C : ℝ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2) (hp : 1 ≤ P)
    (hph : P ≤ h) (hs : P^3 ≤ N*h) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (packSum N X h (Ioc P N)) N ≤
      (2304*C+3136*Real.exp 6)*N*h*(Real.log N)^2 := by
  have hhn : h ≤ N := by have := cube_half N h hn hh;omega
  have e : power2 (rawClipped X h) N ≤ 128*C*(1+Real.log N)^2*N*h := by
    have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
    rw [min_eq_left hhn] at j
    have p := haar_step N X h
    have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
    linarith
  have q := model_power N X h P (trueCoeff N) (49*Real.exp 6) (by positivity)
    ⟨hp,hph,hs,prefix_spectrum N P (hph.trans hhn)⟩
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
  have w : (h:ℝ) ≤ 4*h*(Real.log N)^2 := by
    have y : 1 ≤ 4*(Real.log N)^2 := by nlinarith
    linarith [(Nat.cast_le.mpr hph : (P:ℝ) ≤ h),mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) h)]
  linarith [mul_le_mul_of_nonneg_right v (show 0 ≤ C*N*h by positivity),
    mul_le_mul_of_nonneg_left w (show 0 ≤ Real.exp 6*N by positivity)]

def rampCost (C E : ℝ) := 2*E+8192+20736*C+3136*Real.exp 6

theorem ramp_cost (N X M h P Q T G : ℕ) (C E : ℝ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2)
    (hp : 1 ≤ P) (hph : P ≤ h) (hs : P^3 ≤ N*h) (hq : Q ≤ N/2) (ht : T ≤ N/2)
    (hm : M ≤ N) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) (he : HasRampLoss E) :
    |pruned N X M h P Q T G - rampCross N X M h P Q T G| ≤ rampCost C E*N*h*Real.log N := by
  have hpn : P ≤ N/2 := by
    have : 2*h ≤ N := cube_half N h hn hh
    omega
  have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
  rw [ramp_split _ _ _ _ _ _ _ _ hpn hq ht hm (by omega),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),cv_swap]
  apply le_of_mul_le_mul_left _ l
  have y := cv_young (packSum N X h (Ioc P N)) (rampFocus N X h) M (Real.log N) l.le
  have b := (power_mono _ hm).trans (ramp_focus_energy N X h C E hn hh (by omega) (by omega) hc s he)
  have a := (power_mono _ hm).trans (ramp_tail_energy N X h P C hn hh hp hph hs hx hc s)
  unfold rampCost
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (Real.log N))]

def rampBand (N X h P Q T G : ℕ) : ℝ :=
  (11*rampCross N X N h P Q T G + 8*rampCross N X (N-h) h P Q T G +
    2*rampCross N X (N-2*h) h P Q T G)/(12*h)

def midBand (N X h P Q T G : ℕ) : ℝ :=
  if 16 ≤ N ∧ N < h^2 ∧ h^3 ≤ N^2 then rampBand N X h P Q T G else edgeBand N X h P Q T G

def midCross (N L : ℕ) :=
  ∑ k ∈ range L, midBand N (cutoffH L) (2^k) (edgeCut N k)
    (wideQ N) (Nat.nthRoot 3 (N^2)) (sharedCut N (2^k))

lemma mid_band (N X h P G : ℕ) (C E : ℝ) (hn : 3 ≤ N) (hp : 1 ≤ P)
    (hph : P ≤ h) (hs : P^3 ≤ N*h) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C)
    (he0 : 0 ≤ E) (he : HasRampLoss E) :
    |edgeBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G -
      midBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G| ≤
      2*rampCost C E*N*Real.log N := by
  have hl : 0 < Real.log N := by linarith [log_lower N (by omega)]
  unfold midBand
  split
  · rename_i ht
    rw [edgeBand,ite_eq_right (by omega : ¬ (16 ≤ N ∧ h^2 ≤ N))]
    obtain ⟨a,b⟩ := half_limits N ht.1
    have f (M : ℕ) (hm : M ≤ N) := abs_le.mp
      (ramp_cost N X M h P _ _ G C E ht.1 ht.2.2 hp hph hs a b hm hx hc s he)
    have v := f N le_rfl
    have w := f (N-h) (by omega)
    have z := f (N-2*h) (by omega)
    have hh : 0 < h := by omega
    unfold prunedBand rampBand
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith
  · rw [sub_self,abs_zero]; unfold rampCost;positivity

theorem mid_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - midCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,v⟩ := interior_compare rh
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨E,he,b⟩ := ramp_loss_cost
  refine ⟨K+12*rampCost C E,by unfold rampCost;positivity,?_⟩
  intro N L hn a
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply (abs_sub_le _ (interiorCross N L) _).trans
  have y : |interiorCross N L - midCross N L| ≤ L*(2*rampCost C E*N*Real.log N) := by
    unfold interiorCross midCross
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*rampCost C E*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        have hp : 1 ≤ edgeCut N k := by
          refine le_min (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
          rw [Nat.le_nthRoot_iff (by decide : 3 ≠ 0),one_pow]
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact mid_band _ _ _ _ _ C E hn hp (min_le_left _ _)
          ((Nat.le_nthRoot_iff (by decide : 3≠0)).mp (min_le_right _ _)) hx hc.le s he b
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [v N L hn a,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (show 0 ≤ 2*rampCost C E*N*Real.log N by unfold rampCost;positivity)]

def MidBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |midCross N L| ≤ K*N*(Real.log N)^2

theorem rh_mid_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → MidBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := mid_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := mid_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K+2,by positivity,?_⟩
    intro N hn
    by_cases n : N = 2
    · subst N
      have e : tri 2 raw raw = 1 := by
        norm_num [tri,show Icc 1 2 = ({1,2}:Finset ℕ) by decide,raw]
      rw [e,abs_one]
      have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_nonneg (add_nonneg hb.le hk.le) (sq_nonneg (Real.log 2))]
    have n3 : 3 ≤ N := by omega
    obtain ⟨L,a⟩ := choose_hscale N hn
    have e := abs_le.mp (c N L n3 a)
    have d := abs_le.mp (b N L n3 a)
    have z : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    rw [abs_le]; constructor <;> linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.mid_compare
#print axioms TriangleSpectrum.rh_mid_iff
