import BlueCount
import RHFar
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueCount
noncomputable section
set_option maxHeartbeats 600000

def SignedCountBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L → N ≤ (2^L)^2 →
    |∑ k ∈ range L, signedBand N (2^L) (2^k)| ≤ K*N*(Real.log N)^2

lemma tiny_scale (N L : ℕ) (hn : 3 ≤ N) (a : admissible N L) (hs : ¬N ≤ (2^L)^2) :
    (N:ℝ) ≤ 10^25 := by
  have p := log_lower N (by omega)
  have l : 0 < Real.log N := by linarith
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have t : ((2:ℝ)^L)^2 ≤ N := by exact_mod_cast (le_of_not_ge hs)
  have b : (N:ℝ) ≤ 16*(1+Real.log N)^4 := by
    apply le_of_mul_le_mul_right _ np
    have q := pow_le_pow_left₀ np.le a.2.1 2
    linarith only [q,mul_le_mul_of_nonneg_left t (show 0 ≤ (1+Real.log N)^4 by positivity)]
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log N) (show 1+Real.log N ≤ 3*Real.log N by linarith) 4
  have d := Real.pow_div_factorial_le_exp _ l.le 5
  rw [Real.exp_log np] at d
  norm_num [Nat.factorial] at d
  have f : Real.log N ≤ 155520 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Real.log N)^4 by positivity)
    linarith only [b,c,d]
  linarith only [b,c,pow_le_pow_left₀ l.le f 4]

lemma tiny_tri (N : ℕ) (hn : 2 ≤ N) (ht : (N:ℝ) ≤ 10^25) :
    |tri N raw raw| ≤ 10^26*N*(Real.log N)^2 := by
  have l := log_lower N hn
  have p : 0 < Real.log N := by linarith
  have z (i : ℕ) (hi : i ∈ Icc 1 N) : |raw i| ≤ 3*Real.log N := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have u : vonMangoldt i ≤ Real.log N :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast b))
    unfold raw
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ vonMangoldt i from vonMangoldt_nonneg]
  unfold tri
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Icc 1 N, (N:ℝ)*(3*Real.log N)^2 := by
      refine sum_le_sum fun i hi => ?_
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans (b:=∑ _j ∈ Icc 1 (N-i), (3*Real.log N)^2)
      · refine sum_le_sum fun j hj => ?_
        rw [abs_mul,sq]
        exact mul_le_mul (z i hi) (z j (Icc_subset_Icc le_rfl (Nat.sub_le N i) hj)) (abs_nonneg _) (by positivity)
      · rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N-i+1-1 ≤ N by omega)) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ N*(Real.log N)^2 by positivity),
        show 0 ≤ N*(Real.log N)^2 by positivity]

theorem count_iff (rh : RiemannHypothesis) : SharpBound ↔ SignedCountBound := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨A,ha,a⟩ := comparison C hc.le s
  obtain ⟨B,hb,b⟩ := signed_transfer C hc.le s
  have t (N L : ℕ) (hn : 3 ≤ N) (h : admissible N L) (hs : N ≤ (2^L)^2) :
      |tri N raw raw - ∑ k ∈ range L, signedBand N (2^L) (2^k)| ≤ (A+B)*N*(Real.log N)^2 := by
    have hl : 0 < L := by by_contra! v; rw [show L=0 by omega,pow_zero,one_pow] at hs; omega
    have c := (abs_sum_le_sum_abs _ _).trans (b N L L (by omega) hl hs h.2.2 le_rfl)
    rw [sum_sub_distrib] at c
    apply (abs_sub_le _ (remainderH N L) _).trans
    exact (add_le_add (a N L hn h) c).trans_eq (by ring)
  constructor
  · rintro ⟨K,hk,g⟩
    refine ⟨K+A+B,by positivity,?_⟩
    intro N L hn h hs
    have q := abs_le.mp (t N L hn h hs)
    have z := abs_le.mp (g N (by omega))
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨K,hk,g⟩
    refine ⟨K+A+B+10^26,by positivity,?_⟩
    intro N hn
    have u : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    by_cases v : (N:ℝ) ≤ 10^25
    · linarith only [tiny_tri N hn v,mul_nonneg (show 0 ≤ K+A+B by positivity) u]
    have n3 : 3 ≤ N := by
      by_contra! w
      rw [show N=2 by omega] at v
      norm_num at v
    obtain ⟨L,h⟩ := choose_hscale N hn
    have hs : N ≤ (2^L)^2 := by_contra fun e => v (tiny_scale N L n3 h e)
    have q := abs_le.mp (t N L n3 h hs)
    have z := abs_le.mp (g N L n3 h hs)
    rw [abs_le]; constructor <;> linarith

theorem RH_signed_count_exact :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → SignedCountBound) :=
  ⟨fun h rh => (count_iff rh).mp (h rh),fun h rh => (count_iff rh).mpr (h rh)⟩
end
end TriangleSharp.BlueCount
#print axioms TriangleSharp.BlueCount.RH_signed_count_exact
