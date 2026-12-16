import BlueLateMatrix

open Finset BlueDropPrefix BlueExplicitMatrix BlueLayerCut BlueShortBudget BlueLateMatrix
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueNoPrefix
noncomputable section
set_option maxHeartbeats 900000

def cutoff (j : ℕ) := Nat.log 2 ((j+1)^2)
lemma threshold (j m : ℕ) : m ≤ cutoff j ↔ (2:ℝ)^m ≤ ((j:ℝ)+1)^2 := by
  unfold cutoff
  rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity : (j+1)^2 ≠ 0)]
  norm_cast

lemma covers (j : ℕ) : Covers j (cutoff j) := by
  intro n _ hn
  apply (threshold j n).mpr
  have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact hn.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left
    (by positivity) (by linarith [Real.log_two_lt_d9])) 2)

def Small :=
  ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ,
    ∑ m ∈ (range j).filter (fun m : ℕ => (2:ℝ)^m ≤ ((j:ℝ)+1)^2), cost j m ≤ A*((j:ℝ)+1)^2

theorem triangle (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (D B : ℝ) (hd : 0 < D) (hb : 0 ≤ B)
    (small : Small)
    (hlocal : ∀ j : ℕ, LocalAfter s (fun i => (Z.zero i).im) D j (cutoff j))
    (hmid : BlueLorentz.Central s (fun i => (Z.zero i).im) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 := by
  obtain ⟨A,hA,hl⟩ := BlueLorentz.low_all hRH Z s hs
  obtain ⟨U,hU,hu⟩ := small
  let C := 512*D*(A+2)+64*D*(A+B+1)
  have hc : 0 < C := by unfold C; positivity
  have hv : 1 ≤ U+C+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨164352*(U+C+1),by positivity,BlueUniformShort.triangle_log _ hv ?_⟩
  intro j
  have htail := late_cost s (fun i => (Z.zero i).im) D A B hd hA.le j (cutoff j)
    (covers j) (fun t => hl t j) (hmid j) (hlocal j)
  have hfront := hu j
  have hpart : short j = (∑ m ∈ (range j).filter
      (fun m : ℕ => (2:ℝ)^m ≤ ((j:ℝ)+1)^2), cost j m) + ∑ m ∈ late j (cutoff j), cost j m := by
    unfold short late
    simp_rw [← threshold j,← not_le]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hpart]
  refine (add_le_add hfront htail).trans ?_
  change U*((j:ℝ)+1)^2 + C*((j:ℝ)+1)^2 ≤ _
  linarith [sq_nonneg ((j:ℝ)+1)]

end
end BlueNoPrefix
#print axioms BlueNoPrefix.triangle
