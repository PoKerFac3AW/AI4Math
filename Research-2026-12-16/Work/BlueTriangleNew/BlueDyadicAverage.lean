import BlueMicroAverage
import BlueRHMicroPairs

open Finset MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
set_option maxHeartbeats 800000
namespace BlueDyadicAverage
noncomputable section

abbrev window (j : ℕ) := Set.Icc ((j:ℝ)*Real.log 2 - 2) ((j:ℝ)*Real.log 2 + 2)

theorem overlap (J : ℕ) (y : ℝ) :
    ((range (J+1)).filter (fun j => y ∈ window j)).card ≤ 9 := by
  let s := (range (J+1)).filter (fun j => y ∈ window j)
  change s.card ≤ 9
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi : i ∈ s := min'_mem s hs
    have hsub : s ⊆ Icc i (i+8) := by
      intro j hj
      refine mem_Icc.mpr ⟨min'_le s j hj, ?_⟩
      obtain ⟨_,h₁⟩ := (mem_filter.mp hi).2
      obtain ⟨h₂,_⟩ := (mem_filter.mp hj).2
      by_contra! h
      have hc : (i:ℝ)+8 < j := by exact_mod_cast h
      nlinarith [Real.log_two_gt_d9]
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp hs]; simp

def G (s : Finset ℕ) (x : ℕ → ℝ) (y : ℝ) :=
  BlueMicroPairs.form s x (fun _ _ => 1) y

lemma G_nonneg (s : Finset ℕ) (x : ℕ → ℝ) (y : ℝ) : 0 ≤ G s x y := by
  have he : G s x y = (∑ i ∈ s, Real.cos (y*x i))^2 + (∑ i ∈ s, Real.sin (y*x i))^2 := by
    simp only [G, BlueMicroPairs.form, one_mul, mul_sub, Real.cos_sub,
      sum_add_distrib, sq, sum_mul_sum]
  rw [he]
  positivity

lemma G_cont (s : Finset ℕ) (x : ℕ → ℝ) : Continuous (G s x) := by
  unfold G BlueMicroPairs.form
  fun_prop

lemma G_int (s : Finset ℕ) (x : ℕ → ℝ) (H : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u^2))*G s x (H*u)) := by
  simp only [G, BlueMicroPairs.form, one_mul, mul_sum]
  refine integrable_finsetSum s fun i _ => integrable_finsetSum s fun j _ => ?_
  convert BlueGaussianAverage.gaussian_cos_integrable 0 (H*(x i-x j)) using 1
  ext u
  simp only [zero_add]
  ring_nf

theorem packing (s : Finset ℕ) (x : ℕ → ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    (∑ j ∈ range (J+1), ∫ y in window j, G s x y) ≤
      (J:ℝ) * (9*Real.exp 9) * ∫ u : ℝ, Real.exp (-(u^2))*G s x (J*u) := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0:ℝ) < J := by linarith
  let F (y : ℝ) := ∑ j ∈ range (J+1), (window j).indicator (G s x) y
  have hf (j : ℕ) : Integrable ((window j).indicator (G s x)) :=
    ((G_cont s x).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hF : Integrable F := integrable_finsetSum _ (fun j _ => hf j)
  have hscale : (∑ j ∈ range (J+1), ∫ y in window j, G s x y) =
      (J:ℝ) * ∫ u : ℝ, F (J*u) := by
    rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr hJ0),
        ← mul_assoc, mul_inv_cancel₀ hJ0.ne', one_mul]
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf j)]
    simp_rw [window, integral_indicator measurableSet_Icc]
  rw [hscale, mul_assoc, ← integral_const_mul (9*Real.exp 9)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrable_comp_mul_left_iff F hJ0.ne').mpr hF) ((G_int s x J).const_mul _) ?_) hJ0.le
  intro u
  let z := (range (J+1)).filter (fun j => (J:ℝ)*u ∈ window j)
  have hz : F (J*u) = (z.card:ℝ)*G s x (J*u) := by
    have he : (z.card:ℝ)*G s x (J*u) = ∑ _j ∈ z, G s x (J*u) := by simp
    rw [he]
    unfold F z
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : (J:ℝ)*u ∈ window j <;> simp [h]
  change F (J*u) ≤ 9 * Real.exp 9 * (Real.exp (-(u^2))*G s x (J*u))
  rw [hz, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (G_nonneg _ _ _)
  by_cases hu : z.Nonempty
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
    have hj' : (j:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have h₃ : -3 ≤ u := by
      apply le_of_mul_le_mul_left _ hJ0
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Real.log_two_gt_d9]
    have h₄ : u ≤ 3 := by
      apply le_of_mul_le_mul_left _ hJ0
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Real.log_two_lt_d9]
    have hc : (z.card:ℝ) ≤ 9 := by exact_mod_cast overlap J (J*u)
    rw [mul_assoc, ← Real.exp_add]
    exact hc.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by nlinarith)))
  · rw [not_nonempty_iff_eq_empty.mp hu, card_empty, Nat.cast_zero]
    positivity
theorem rh_pack (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℝ), Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
       (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
       ∀ (J : ℕ), Real.log T ≤ J →
        (∑ j ∈ range (J+1), ∫ y in window j, G s (fun i => (Z.zero i).im) y) ≤
          A * J * T * Real.log T := by
  obtain ⟨K,hK,hk⟩ := BlueRHMicro.pairs hRH
  have hm := BlueGaussianAverage.mass_nonneg
  have hc := BlueMicroAverage.C_nonneg
  refine ⟨9 * Real.exp 9 * BlueGaussianAverage.mass * BlueMicroAverage.C * K + 1,
    by positivity, ?_⟩
  intro T hT Z s hs J hJ
  have ht : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hl : 8 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos _) hT
  have hl0 : 0 < Real.log T := by linarith
  have hj : 0 < (J:ℝ) := by linarith
  have hj' : 1 ≤ J := by exact_mod_cast (show (1:ℝ) ≤ J by linarith)
  let x := fun i => (Z.zero i).im
  have hav := BlueMicroAverage.average s x (fun _ _ => 1) 0 J (2 / Real.log T) hj
    (by rw [← mul_div_assoc, le_div_iff₀ hl0]; linarith) (by intros; norm_num)
  simp only [zero_add] at hav
  refine (packing s x J hj').trans ?_
  refine (mul_le_mul_of_nonneg_left (hav.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk T hT Z s hs) hc) hm)) (by positivity)).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hj.le ht.le) hl0.le]

end
end BlueDyadicAverage
#print axioms BlueDyadicAverage.packing

#print axioms BlueDyadicAverage.rh_pack

