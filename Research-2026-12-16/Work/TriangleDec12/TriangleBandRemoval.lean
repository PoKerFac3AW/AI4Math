import TrianglePrimeInterior
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma energy_mono (f : ℕ → ℝ) (h M T : ℕ) (hm : M ≤ T) :
    energy f M h ≤ energy f T h := by
  unfold energy
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm)) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  have e : win f M h i = win f T h i := by
    unfold win
    refine sum_subset (Icc_subset_Icc le_rfl hm) fun a ha hb => ?_
    simp only [mem_Icc] at ha hb
    exact ite_eq_right (by omega)
  rw [e]

lemma corr_polar (f g : ℕ → ℝ) (M h : ℕ) (u : ℝ) :
    2*u*(corr f M h - corr (mix f g (-1)) M h) =
      corr (mix f g u) M h - corr (mix f g (-u)) M h - 2*u*corr g M h := by
  simp only [corr,mix_win,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  ring

def bandsFor (f : ℕ → ℝ) (N h : ℕ) :=
  (corr f N h - corr f (N+2*h) h)/(4*h)

lemma corr_family (f : ℕ → ℝ) (N T L : ℕ) (hn : ∀ k < L, N+2*2^k ≤ T) :
    (∑ k ∈ range L, |bandsFor f N (2^k)|) ≤ budget T L f / 2 := by
  unfold budget
  rw [sum_range_succ,add_div]
  apply le_add_of_le_of_nonneg _ (by unfold energy; positivity)
  rw [sum_div]
  refine sum_le_sum fun k hk => ?_
  have ht := hn k (mem_range.mp hk)
  have a := (energy_le f N (2^k)).trans (energy_mono f _ _ T (by omega))
  have b := (energy_le f (N+2*2^k) (2^k)).trans (energy_mono f _ _ T ht)
  unfold bandsFor
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<4*↑(2^k:ℕ))]
  push_cast
  field_simp
  linarith [abs_sub (corr f N (2^k)) (corr f (N+2*2^k) (2^k))]

theorem band_cost (N T L : ℕ) (f g : ℕ → ℝ) (u : ℝ) (hu : 1 ≤ u)
    (hn : ∀ k < L, N+2*2^k ≤ T) :
    2*u*(∑ k ∈ range L, |bandsFor f N (2^k) - bandsFor (mix f g (-1)) N (2^k)|) ≤
      budget T L f + 2*u^2*budget T L g := by
  have hp : 0 ≤ u := by linarith
  let P := mix f g u
  let Q := mix f g (-u)
  have e (h : ℕ) : 2*u*(bandsFor f N h - bandsFor (mix f g (-1)) N h) =
      bandsFor P N h - bandsFor Q N h - 2*u*bandsFor g N h := by
    unfold bandsFor P Q
    simp only [← sub_div,← mul_div_assoc]
    congr 1
    linear_combination corr_polar f g N h u - corr_polar f g (N+2*h) h u
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range L, (|bandsFor P N (2^k)| + |bandsFor Q N (2^k)| + 2*u*|bandsFor g N (2^k)|) := by
      refine sum_le_sum fun k hk => ?_
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2*u),← abs_mul,e,← abs_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ budget T L P / 2 + budget T L Q / 2 + 2*u*(budget T L g / 2) := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      exact add_le_add (add_le_add (corr_family P N T L hn) (corr_family Q N T L hn))
        (mul_le_mul_of_nonneg_left (corr_family g N T L hn) (by positivity))
    _ ≤ _ := by
      have b : 0 ≤ budget T L g := by unfold budget energy; positivity
      have d := mul_le_mul_of_nonneg_right (show u ≤ u^2 by nlinarith) b
      unfold P Q
      linarith [parallelogram T L f g u]
end
end TriangleSharp
#print axioms TriangleSharp.band_cost
