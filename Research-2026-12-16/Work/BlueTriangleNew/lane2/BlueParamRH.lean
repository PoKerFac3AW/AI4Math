import BlueSelect
open Finset TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def selCost (m : ℕ) (C D : ℝ) :=
  2304*C+3136*Real.exp 6+3*blockCost m D+bulkK

theorem select_cost (N X M h P Q T G m : ℕ) (C D : ℝ) (hn : 16 ≤ N)
    (hh : h^2 ≤ N) (hp : 1 ≤ P) (hph : P ≤ h) (hx : 2*h+1 ≤ X) (hM : M ≤ N)
    (hg : N < G^2) (hl : G ≤ N/m+1) (hz : 2*h ≤ G)
    (hq : Q ≤ N/m) (ht : T ≤ N/m) (hm : 2 ≤ m)
    (hc : 0 ≤ C) (s : SelbergInput C) (hd : 0 ≤ D) (a : flagCost m N D) :
    |pruned N X M h P Q T G - selective N X M h P Q T G m| ≤ selCost m C D*N*h*Real.log N := by
  let R := packSum N X h (rough N m)
  let A := packSum N X h (Ioc P N)
  have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
  have sq := hg.trans_le (Nat.pow_le_pow_left hl 2)
  have b : power2 R M ≤ blockCost m D*N*h :=
    (power_mono _ hM).trans (rough_power N X h m D hm (by omega) hh (by omega) sq hd a)
  have t : power2 A M ≤ (2304*C+3136*Real.exp 6)*N*h*(Real.log N)^2 :=
    (power_mono _ hM).trans (tail_energy N X h P C hn hh hp hph hx hc s)
  have u : |2*cv R A M| ≤ (2304*C+3136*Real.exp 6+blockCost m D)*N*h*Real.log N := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),cv_swap]
    apply le_of_mul_le_mul_left _ l
    linarith [cv_young A R M (Real.log N) l.le,mul_le_mul_of_nonneg_left b (sq_nonneg (Real.log N))]
  have v : |cv R R M| ≤ 2*blockCost m D*N*h*Real.log N := by
    linarith [cv_young R R M 1 (by norm_num),mul_le_mul_of_nonneg_left
      (log_lower N (by omega)) (show 0 ≤ blockCost m D*N*h by unfold blockCost;positivity)]
  have w := group_square_cost N X M h (N/m+1) (by omega) sq (hz.trans hl) (by omega) hM
  rw [selective_split _ _ _ _ _ _ _ _ _ hg hl (by omega) hq ht]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add u v)) w).trans
  unfold selCost;exact le_of_eq (by ring)

def paramBand (N X h P Q T G m : ℕ) :=
  if 16 ≤ N ∧ h^2 ≤ N ∧ m^2 ≤ N ∧ G ≤ N/m+1 ∧ Q ≤ N/m ∧ T ≤ N/m then
    (11*selective N X N h P Q T G m + 8*selective N X (N-h) h P Q T G m +
    2*selective N X (N-2*h) h P Q T G m)/(12*h)
  else midBand N X h P Q T G

def paramCross (m N L : ℕ) :=
  ∑ k ∈ range L, paramBand N (cutoffH L) (2^k) (edgeCut N k)
    (wideQ N) (Nat.nthRoot 3 (N^2)) (sharedCut N (2^k)) m

def paramK (m : ℕ) (C D E : ℝ) := 2*apexCost C E + 2*selCost m C D

lemma param_band (N X h P G m : ℕ) (C D E : ℝ) (hn : 3 ≤ N) (hp : 1 ≤ P)
    (hph : P ≤ h) (hx : 2*h+1 ≤ X) (hg : N < G^2) (hz : 2*h ≤ G) (hm : 2 ≤ m)
    (hc : 0 ≤ C) (s : SelbergInput C) (hd : 0 ≤ D) (a : m^2 ≤ N → flagCost m N D)
    (he0 : 0 ≤ E) (he : HasNon E) :
    |midBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G -
      paramBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G m| ≤
      paramK m C D E*N*Real.log N := by
  have hl : 0 < Real.log N := by linarith [log_lower N (by omega)]
  unfold paramBand
  split
  · rename_i ht
    obtain ⟨n,y,t,u,b,c⟩ := ht
    rw [midBand,ite_eq_right (by omega : ¬ (16 ≤ N ∧ N < h^2 ∧ h^3 ≤ N^2))]
    have e := edge_band N X h P G C E hn hp hph hx hc s he0 he
    rw [abs_sub_comm] at e
    apply (abs_sub_le _ (prunedBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G) _).trans
    rw [paramK,add_mul,add_mul]
    apply add_le_add e
    have f (M : ℕ) (hM : M ≤ N) := abs_le.mp
      (select_cost N X M h P _ _ G m C D n y hp hph hx hM hg u hz b c hm hc s hd (a t))
    have v := f N le_rfl
    have w := f (N-h) (by omega)
    have z := f (N-2*h) (by omega)
    have hh : 0 < h := by omega
    unfold prunedBand
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith
  · rw [sub_self,abs_zero]; unfold paramK apexCost selCost blockCost bulkK;positivity

theorem param_compare (m : ℕ) (hm : 2 ≤ m) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - paramCross m N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,v⟩ := mid_compare rh
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨E,he,b⟩ := nonprime_top_cost
  obtain ⟨D,hd,t⟩ := prime_tail_energy m hm C hc.le s
  refine ⟨K+6*paramK m C D E,by unfold paramK apexCost selCost blockCost bulkK;positivity,?_⟩
  intro N L hn a
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply (abs_sub_le _ (midCross N L) _).trans
  have y : |midCross N L - paramCross m N L| ≤ L*(paramK m C D E*N*Real.log N) := by
    unfold midCross paramCross
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, paramK m C D E*N*Real.log N := by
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
        refine param_band _ _ _ _ _ m C D E hn hp (min_le_left _ _) hx ?_ ?_ hm hc.le s hd
          (fun u j v => t N j u v) he b
        · exact (Nat.lt_pow_nthRoot_add_one (by decide : 2≠0) N).trans_le
            (Nat.pow_le_pow_left (le_max_left _ _) 2)
        · unfold sharedCut;omega
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [v N L hn a,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (show 0 ≤ paramK m C D E*N*Real.log N by unfold paramK apexCost selCost blockCost bulkK;positivity)]

def ParamBound (m : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |paramCross m N L| ≤ K*N*(Real.log N)^2

theorem rh_param_iff (m : ℕ) (hm : 2 ≤ m) :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → ParamBound m) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := param_compare m hm rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := param_compare m hm rh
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
#print axioms TriangleSpectrum.param_compare
#print axioms TriangleSpectrum.rh_param_iff
