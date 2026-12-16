import BlueTrueCross
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
lemma win_twice (f : ℕ → ℝ) (N h i : ℕ) :
    win f N (2*h) i = win f N h i + win f N h (i-h) := by
  unfold win
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have := mem_Icc.mp ha
  split_ifs <;> first | ring1 | omega

lemma haar_step (N X h : ℕ) :
    power2 (rawClipped X h) N + energy raw N (2*h) ≤ 4 * energy raw N h := by
  let a := win raw N h
  have z : a 0 = 0 := by
    unfold a win
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    have := mem_Icc.mp hi
    omega
  have b : (∑ i ∈ range (N+1), a (i-h)^2) ≤ power2 a N := by
    rw [← sum_range_add_sum_Ico _ (show min h (N+1) ≤ N+1 from min_le_right _ _)]
    rw [sum_eq_zero (s:=range (min h (N+1))) (by
      intro i hi
      have := mem_range.mp hi
      simp [show i-h=0 by omega,z]),zero_add]
    rw [← sum_image (f:=fun i : ℕ => a i ^ 2) (g:=fun i : ℕ => i-h) (by
      intro i hi j hj eq
      simp only [mem_coe,mem_Ico] at hi hj
      change i-h=j-h at eq
      omega)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_Ico.mp hj
      rw [mem_range]; omega
    · intros; positivity
  calc
    _ ≤ ∑ i ∈ range (N+1), (2*a i^2 + 2*a (i-h)^2) := by
      rw [power2,energy,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have hin : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [win_twice,rawClipped,haar,← box_eq raw N h i hin,
        ← box_eq raw N h (i-h) (by omega)]
      change (if X < i then a i-a (i-h) else 0)^2 + (a i + a (i-h))^2 ≤ _
      split <;> nlinarith [sq_nonneg (a i-a (i-h))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      change 2*power2 a N + _ ≤ 4*power2 a N
      linarith

theorem haar_dyadic (N X L : ℕ) (hn : 2 ≤ N) :
    (∑ k ∈ range L, power2 (rawClipped X (2^k)) N / ((2:ℝ)^k)^2) ≤ 40*N*Real.log N := by
  let E (k : ℕ) := 4 * energy raw N (2^k) / ((2:ℝ)^k)^2
  calc
    _ ≤ ∑ k ∈ range L, (E k - E (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      unfold E
      rw [pow_succ' (2:ℕ),pow_succ' (2:ℝ),mul_pow,
        show 4 * energy raw N (2*2^k) / (2^2 * ((2:ℝ)^k)^2) =
          energy raw N (2*2^k) / ((2:ℝ)^k)^2 by ring, ← sub_div]
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (haar_step N X (2^k))) (by positivity)
    _ ≤ E 0 := by
      rw [sum_range_sub']
      exact sub_le_self _ (by unfold E energy; positivity)
    _ ≤ _ := by
      simp only [E,pow_zero,one_pow,div_one]
      have y := diag_bound raw N 1
      have t := trivE raw N 1
      have c : (∑ a ∈ Icc 1 N, raw a ^ 2) ≤ 10*N*Real.log N := cheb N hn
      norm_num at y t
      linarith
end
end BlueMobius
#print axioms BlueMobius.haar_dyadic