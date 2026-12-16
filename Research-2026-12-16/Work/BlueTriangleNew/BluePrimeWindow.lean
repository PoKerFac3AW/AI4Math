import BluePrimeCharge
import BlueNoPrefix
open Finset BlueDropPrefix BlueExplicitMatrix BlueShortBudget BlueLateMatrix BlueCellAccounting Filter
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BluePrimeWindow
noncomputable section
set_option maxHeartbeats 1400000

lemma price : ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, m < j →
    cost j m ≤ 200000*((j:ℝ)+1+(2:ℝ)^m) := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp dy_charge
  apply eventually_atTop.mpr
  refine ⟨t₀+1,?_⟩
  rintro (_|t) hj m hm
  · omega
  have hh : (2:ℕ)^m ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := ht t (by omega) (2^m) hh
  have h₂ := ht (t+1) (by omega) (2^m) (Nat.pow_le_pow_right (by decide) (by omega))
  have he := exchange (2^t) (2^m) hh
  rw [show 2^t+2^t = (2:ℕ)^(t+1) by rw [pow_succ,mul_two],
    show 2^(t+1)+2^(t+1) = (2:ℕ)^(t+1+1) by rw [pow_succ (2:ℕ) (t+1),mul_two],
    ← sum_Ico_consecutive (charge (2^m)) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))] at he
  rw [show 2^t+2^t = (2:ℕ)^(t+1) by rw [pow_succ,mul_two]] at h₁
  rw [show 2^(t+1)+2^(t+1) = (2:ℕ)^(t+1+1) by rw [pow_succ (2:ℕ) (t+1),mul_two]] at h₂
  unfold cost B block
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) (Nat.cast_nonneg _))).trans ?_)
  push_cast
  rw [pow_succ (2:ℝ) t]
  linarith [show 0 ≤ (2:ℝ)^t * 2^m * (t:ℝ) by positivity,
    show 0 ≤ (2:ℝ)^t * 2^m * 2^m by positivity,show 0 ≤ (2:ℝ)^t * 2^m by positivity]

theorem small_cost : BlueNoPrefix.Small := by
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp price
  let A := ∑ j ∈ range j₀, short j
  have hA : 0 ≤ A := sum_nonneg fun _ _ => short_nn _
  refine ⟨3*200000+A,by positivity,?_⟩
  intro j
  by_cases he : j₀ ≤ j
  · let f := fun m : ℕ => 200000*((j:ℝ)+1+(2:ℝ)^m)
    have htop := BlueSeparatedRows.upper j f 200000 (by norm_num) (fun _ _ => le_rfl)
    refine (sum_le_sum fun m hm => hj j he m (mem_range.mp (mem_filter.mp hm).1)).trans ?_
    refine le_trans (b := ∑ m ∈ BlueSeparatedRows.top j, f m) ?_
      (htop.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (sq_nonneg _)))
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp hm).1)),
        (mem_filter.mp hm).2⟩
    · intro m _ _;positivity
  · have hs : short j ≤ A := single_le_sum (f := short) (fun _ _ => short_nn _)
      (mem_range.mpr (by omega))
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => cost_nn _ _)).trans
      (hs.trans ?_)
    have h1 : 1 ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (by simp)
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3*200000)).trans
      (le_mul_of_one_le_right (by positivity) h1)

theorem triangle (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (D B : ℝ) (hd : 0 < D) (hb : 0 ≤ B)
    (hlocal : ∀ j : ℕ, LocalAfter s (fun i => (Z.zero i).im) D j (BlueNoPrefix.cutoff j))
    (hmid : BlueLorentz.Central s (fun i => (Z.zero i).im) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 :=
  BlueNoPrefix.triangle hRH Z s hs D B hd hb small_cost hlocal hmid

#print axioms price
#print axioms small_cost
#print axioms triangle
end
end BluePrimeWindow
