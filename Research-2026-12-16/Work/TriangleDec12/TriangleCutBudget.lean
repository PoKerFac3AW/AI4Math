import TriangleHaarFar
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def shifted (X h : ℕ) (b : ℕ → ℝ) (i : ℕ) :=
  if X < i then haar raw h i - b i else 0

lemma remove_power (N X h : ℕ) (b : ℕ → ℝ) :
    power2 (fun i => haar raw h i - shifted X h b i) N ≤ 4*energy raw X h + power2 b N := by
  apply le_trans _ (add_le_add (power_haar raw X h) le_rfl)
  calc
    _ ≤ ∑ i ∈ range (N+1), ((if i ≤ X then haar raw h i ^ 2 else 0) + b i ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      simp only [shifted]
      by_cases e : X < i
      · rw [ite_eq_left e,ite_eq_right (not_le.mpr e),zero_add,sub_sub_cancel]
      · rw [ite_eq_right e,ite_eq_left (le_of_not_gt e),sub_zero]
        exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) (fun _ _ _ => sq_nonneg _)) le_rfl

def adjusted (X M h : ℕ) (v : ℕ → ℝ) := cv (shifted X h v) (shifted X h v) M
def adjBand (N X h : ℕ) (v : ℕ → ℝ) :=
  (11*adjusted X N h v + 8*adjusted X (N-h) h v + 2*adjusted X (N-2*h) h v)/(12*h)

lemma adjusted_cost (N X M h : ℕ) (v : ℕ → ℝ) (u : ℝ) (hu : 1 ≤ u) (hm : M ≤ N) :
    u*|hc raw M h - adjusted X M h v| ≤ 4*energy raw N h + 2*u^2*(4*energy raw X h + power2 v N) := by
  let a := haar raw h
  let b := fun i => a i - shifted X h v i
  have e : hc raw M h - adjusted X M h v = 2*cv a b M - cv b b M := by
    have w : shifted X h v = fun i => a i - b i := by funext; unfold b; ring
    unfold adjusted hc
    rw [w]
    change cv a a M - _ = _
    have z := cv_swap a b M
    unfold cv at *
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    linarith
  have hp : 0 ≤ u := by linarith
  have r : |cv b b M| ≤ power2 b M := by linarith [cv_young b b M 1 (by norm_num)]
  have s : u*|cv b b M| ≤ u^2*power2 b M :=
    mul_le_mul (by nlinarith) r (abs_nonneg _) (sq_nonneg _)
  rw [e]
  have z := mul_le_mul_of_nonneg_left (abs_sub (2*cv a b M) (cv b b M)) hp
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
  have p : power2 a M ≤ 4*energy raw N h := (power_mono _ hm).trans (power_haar _ _ _)
  have q : power2 b M ≤ 4*energy raw X h + power2 v N :=
    (power_mono _ hm).trans (remove_power _ _ _ _)
  linarith [cv_young a b M u hp,mul_le_mul_of_nonneg_left q (sq_nonneg u)]

theorem adj_cost (N X h : ℕ) (v : ℕ → ℝ) (u C D : ℝ) (hu : 1 ≤ u) (hh : 0 < h)
    (hc : 0 ≤ C) (scale : u^2*X ≤ N) (full : windowBound N (C*u^2))
    (small : windowBound X (C*u^2)) (hv : power2 v N ≤ D*N*h) :
    |hband raw N h - adjBand N X h v| ≤ (24*C+4*D)*u*N := by
  have hp : 0 < u := by linarith
  have w (M : ℕ) (a : windowBound M (C*u^2)) : energy raw M h ≤ C*u^2*M*h :=
    (a h).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))
  have b (M : ℕ) (hm : M ≤ N) : |TriangleSharp.hc raw M h - adjusted X M h v| ≤ (12*C+2*D)*u*N*h := by
    apply le_of_mul_le_mul_left _ hp
    apply (adjusted_cost N X M h v u hu hm).trans
    have d := mul_le_mul_of_nonneg_left scale (show 0 ≤ C*u^2*h by positivity)
    linarith [w N full,mul_le_mul_of_nonneg_left (w X small) (sq_nonneg u),mul_le_mul_of_nonneg_left hv (sq_nonneg u)]
  have a := abs_le.mp (b N le_rfl)
  have d := abs_le.mp (b (N-h) (Nat.sub_le _ _))
  have e := abs_le.mp (b (N-2*h) (Nat.sub_le _ _))
  unfold hband adjBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith
end
end TriangleSharp
#print axioms TriangleSharp.adj_cost
