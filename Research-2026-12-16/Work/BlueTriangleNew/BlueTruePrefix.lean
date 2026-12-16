import BlueRHTriangle
open Finset MGWLS BluePrefixRecovery BlueShortBudget BlueExplicitMatrix
open BlueShellEnumeration AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueTruePrefix
noncomputable section
set_option maxHeartbeats 1800000

lemma weight (j : ℕ) :
    ∑ n ∈ range (j+1+1), BluePair.w j n * (((j+1-n:ℕ):ℝ)+1)^2 ≤ 150 := by
  let p := fun x : ℝ => 4*x^2 + 24*x + 84
  let v := fun d : ℕ => (3/4:ℝ)^d * p ((d:ℝ)+2)
  have h (d : ℕ) : (3/4:ℝ)^d * ((d:ℝ)+2)^2 = v d-v (d+1) := by
    unfold v p
    rw [pow_succ,Nat.cast_add,Nat.cast_one];ring
  have hi : (∑ n ∈ range (j+1), BluePair.w j n * (((j+1-n:ℕ):ℝ)+1)^2) =
       ∑ d ∈ range (j+1), (3/4:ℝ)^d * ((d:ℝ)+2)^2 := by
    apply sum_bij' (fun n _ => j-n) (fun n _ => j-n)
    · intro n hn; simp
    · intro n hn; simp
    · intro n hn; simp at hn; omega
    · intro n hn; simp at hn; omega
    · intro n hn
      have hn' : n ≤ j := Nat.le_of_lt_succ (mem_range.mp hn)
      rw [BluePair.w,Nat.sub_eq_zero_of_le hn',add_zero,show j+1-n=j-n+1 by omega]
      push_cast;ring
  rw [sum_range_succ,hi]
  simp_rw [h]
  rw [sum_range_sub']
  have h0 : v 0 = 148 := by norm_num [v,p]
  have ht : 0 ≤ v (j+1) := by unfold v p;positivity
  rw [h0,BluePair.w]
  simp only [Nat.sub_self,Nat.cast_zero,zero_add,one_pow,mul_one,Nat.add_sub_cancel_left,
    Nat.sub_eq_zero_of_le (Nat.le_succ _),pow_one]
  linarith

lemma cost_half (hRH : RHyp) : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, cost (j+1) j ≤ K := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨D,hd,h⟩ := BlueMainBlock.physical hRH Z
  obtain ⟨K,hk,hl⟩ := BlueLorentz.low_all hRH Z (shell Z) (valid Z)
  let γ := fun i => (Z.zero i).im
  refine ⟨1200*D*(K+2),by positivity,?_⟩
  intro j
  let v := BlueExplicitMatrix.row (shell Z) γ D (j+1)
  let C := D*(2:ℝ)^(j+1)*(K+2)
  have hc : 0 ≤ C := by unfold C;positivity
  have hr (n : ℕ) (hn : n ∈ range (j+1+1)) :
      (v n)^2 ≤ C*((((j+1-n:ℕ):ℝ))+1)^2 := by
    unfold v C
    rw [BlueLateMatrix.square _ _ _ hd _ _ (Nat.le_of_lt_succ (mem_range.mp hn)),mul_assoc _ (K+2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb : component (shell Z) γ (j+1) (j+1-n) ≤ K*(((j+1-n:ℕ):ℝ)+1)^2 := hl _ _
    have ht : 1 ≤ (((j+1-n:ℕ):ℝ)+1)^2 := one_le_pow₀ (by simp)
    split
    · subst n; simp only [Nat.sub_zero] at *;linarith
    · linarith
  have hp : (∑ n ∈ range (j+1+1), BluePair.w j n * (v n)^2) ≤ C * 150 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight j) hc)
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hr n hn) (BlueDropPrefix.pos _ _)
  have he := BlueWeightedOverlap.weighted_square (range (j+1+1)) (BluePair.w j) v
    (fun n _ => BlueDropPrefix.pos _ _)
  have hx := mul_le_mul (BluePair.row (j+1+1) j) hp
    (sum_nonneg fun n _ => mul_nonneg (BlueDropPrefix.pos _ _) (sq_nonneg _)) (by norm_num)
  unfold cost
  rw [div_le_iff₀ (by positivity)]
  refine ((h _ _ (Nat.lt_succ_self j)).trans (he.trans hx)).trans (le_of_eq ?_)
  unfold C; ring

theorem prefix_estimate (hRH : RHyp) : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
    P (2^(j+1)) ≤ K*((2:ℝ)^j)^2 := by
  obtain ⟨K,hk,h⟩ := cost_half hRH
  have hb (j : ℕ) : F j ≤ 80*K+1 := by
    induction j with
    | zero => rw [BlueShortBudget.init];linarith
    | succ j ih =>
      have he : cost (j+1) j = 2 * A j := by
        unfold cost A
        rw [pow_succ (2:ℝ) j]
        field_simp
      linarith [contracted j,h j]
  exact ⟨80*K+1,by positivity,fun j => (div_le_iff₀ (by positivity :
    0 < ((2:ℝ)^j)^2)).mp (hb j)⟩

#print axioms prefix_estimate
end
end BlueTruePrefix
