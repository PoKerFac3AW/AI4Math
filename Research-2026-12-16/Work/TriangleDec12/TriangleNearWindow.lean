import TriangleNearRows
open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

def nearSum (S : Finset ℕ) (P G : ℕ) (w : ℕ → Row → ℝ) :=
  ∑ M ∈ S, ∑ x ∈ nearRows M P G, w M x * Real.log x.2.1 * Real.log x.2.2

theorem near_window (S : Finset ℕ) (T P G : ℕ) (w : ℕ → Row → ℝ)
    (ht : 1 ≤ T) (hg : 1 ≤ G) (hs : ∀ M ∈ S, M ≤ T)
    (hw : ∀ M ∈ S, ∀ x ∈ nearRows M P G, |w M x| ≤ 1) :
    |nearSum S P G w| ≤ (S.card:ℝ) * ((T:ℝ)/(P+1)*G*(1+Real.log G)*Real.log T^2) := by
  have lg := Real.log_nonneg (by exact_mod_cast hg : (1:ℝ) ≤ G)
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  unfold nearSum
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun M hm => ?_
  have div : ((M/(P+1):ℕ):ℝ) ≤ (T:ℝ)/(P+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self M (P+1)).trans (hs M hm)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ nearRows M P G, Real.log T^2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨⟨_,hp,hq⟩,hp',hq',_⟩ := (show (x.1 < M+1 ∧ x.2.1 < M+1 ∧ x.2.2 < M+1) ∧
          x.2.1 ∈ primesAbove P x.1 ∧ x.2.2 ∈ primesAbove P (M-x.1) ∧ _ from by
        simpa only [nearRows,mem_filter,mem_product,mem_range] using hx)
      have logb (d : ℕ) (hd : d.Prime) (hd' : d < M+1) : |Real.log d| ≤ Real.log T := by
        have h : (1:ℝ) ≤ d := by exact_mod_cast hd.pos
        rw [abs_of_nonneg (Real.log_nonneg h)]
        exact Real.log_le_log (by linarith) (by exact_mod_cast (Nat.le_of_lt_succ hd').trans (hs M hm))
      rw [abs_mul,abs_mul,sq]
      exact mul_le_mul (by simpa using mul_le_mul (hw M hm x hx) (logb _ (mem_filter.mp hp').2 hp) (abs_nonneg _) zero_le_one)
        (logb _ (mem_filter.mp hq').2 hq) (abs_nonneg _) lt
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (near_card M P G).trans
      gcongr

theorem near_budget (S : Finset ℕ) (T P G : ℕ) (w : ℕ → Row → ℝ)
    (ht : 1 ≤ T) (hg : 1 ≤ G) (hs : ∀ M ∈ S, M ≤ T)
    (hw : ∀ M ∈ S, ∀ x ∈ nearRows M P G, |w M x| ≤ 1)
    (size : (S.card:ℝ)*G*(1+Real.log G)*Real.log T ≤ (P:ℝ)+1) :
    |nearSum S P G w| ≤ (T:ℝ)*Real.log T := by
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  apply (near_window S T P G w ht hg hs hw).trans
  calc
    _ = ((S.card:ℝ)*G*(1+Real.log G)*Real.log T) * (T*Real.log T) / (P+1) := by ring
    _ ≤ ((P:ℝ)+1) * (T*Real.log T) / (P+1) := by gcongr
    _ = _ := by field_simp
end
end TrianglePrimitive
#print axioms TrianglePrimitive.near_budget
