import BlueDyadicAverage
open Finset MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open BlueDyadicAverage
set_option maxHeartbeats 700000
namespace BlueDyadicCubic
noncomputable section

def W (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) := ∫ y in window j, G s x y

lemma crude (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :
    W s x j ≤ 4 * (s.card:ℝ)^2 := by
  have hp (y : ℝ) : G s x y ≤ (s.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ s, ∑ _k ∈ s, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro k hk
        rw [one_mul]
        exact Real.cos_le_one _
      _ = _ := by simp [sq]
  refine (setIntegral_mono_on ((G_cont s x).integrableOn_Icc)
    (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc
    (fun y _ => hp y)).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

def E (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ t ∈ range (j+1), W (s t) x j / (2:ℝ)^t

lemma bound_last (D u : ℝ) (hD : 0 ≤ D) (hu : 1 ≤ u) :
    (u+1)*(D*u^2) ≤ 2*D*u^3 := by
  calc
    _ ≤ (2*u)*(D*u^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

lemma bound_high (A B J u : ℝ) (hb : 0 ≤ B) (hu : 0 ≤ u) :
    A*J*u*J ≤ (A+2*B)*J^2*u := by
  calc
    _ = A*J^2*u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _)) hu

lemma bound_low (A B J : ℝ) (hA : 0 < A) (hb : 0 ≤ B) (hJ : 1 ≤ J) :
    (J+1)*B ≤ (A+2*B)*J^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*J^2 - J - 1 by nlinarith) hb,
        show 0 ≤ A * J^2 by positivity]

theorem cubic (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J →
      (∑ j ∈ range (J+1), E s (fun i => (Z.zero i).im) j) ≤ C * (J:ℝ)^3 := by
  obtain ⟨A,hA,hpack⟩ := rh_pack hRH
  let x := fun i => (Z.zero i).im
  let B := ∑ t ∈ range 12, 4 * ((s t).card:ℝ)^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨2*(A+2*B), by positivity, ?_⟩
  intro J hJ
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have col (t : ℕ) (ht : t ∈ range (J+1)) :
      (∑ j ∈ range (J+1), W (s t) x j / (2:ℝ)^t) ≤ (A+2*B)*J^2 := by
    rw [← sum_div]
    by_cases h : 12 ≤ t
    · have hlog : Real.log ((2:ℝ)^t) ≤ J := by
        rw [Real.log_pow]
        have ht' : (t:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
        nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) t]
      have he : Real.exp 8 ≤ (2:ℝ)^t := by
        rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
        have h' : (12:ℝ) ≤ t := by exact_mod_cast h
        nlinarith [Real.log_two_gt_d9]
      apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)).mpr
      refine (hpack _ he Z (s t) (hs t) J hlog).trans ?_
      refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ A*J*(2:ℝ)^t)).trans ?_
      exact bound_high A B J _ hb (by positivity)
    · have hh : 4 * ((s t).card:ℝ)^2 ≤ B :=
        single_le_sum (f := fun u => 4 * ((s u).card:ℝ)^2) (fun _ _ => by positivity)
          (mem_range.mpr (by omega))
      have hl : (∑ j ∈ range (J+1), W (s t) x j) ≤ (J+1:ℝ)*B := by
        refine (sum_le_sum (s := range (J+1)) (fun j _ => (crude (s t) x j).trans hh)).trans ?_
        simp
      refine (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)^t)).trans ?_
      refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ?_
      exact bound_low A B J hA hb hJ'
  calc
    _ ≤ ∑ j ∈ range (J+1), ∑ t ∈ range (J+1), W (s t) x j / (2:ℝ)^t := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj))
      intro t ht _
      exact div_nonneg (integral_nonneg (G_nonneg _ _)) (by positivity)
    _ = _ := sum_comm
    _ ≤ ∑ _t ∈ range (J+1), (A+2*B)*(J:ℝ)^2 := sum_le_sum col
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact bound_last (A+2*B) J (add_nonneg hA.le (mul_nonneg (by norm_num) hb)) hJ'

end
end BlueDyadicCubic
#print axioms BlueDyadicCubic.cubic
