import TriangleHaarCost
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

theorem adjacent (X h i : ℕ) (hi : X < i) (hh : 2*h ≤ X) :
    keepH X h i = (∑ a ∈ Ioc (i-h) i, primeW 0 a) -
       ∑ a ∈ Ioc (i-2*h) (i-h), primeW 0 a := by
  unfold keepH haar boxW
  rw [ite_eq_left hi,prime_window i h i le_rfl (by omega),
    prime_window (i-h) h (i-h) le_rfl (by omega),show i-h-h=i-2*h by omega]
  ring

lemma hsum_cost (N X L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    u*(∑ k ∈ range L, |hband raw N (2^k) - primeHBand N X (2^k)|) ≤
      8*budget N L raw + 16*u^2*(budget X L raw + budget N L (tailLoss 0)) := by
  rw [mul_sum]
  unfold budget
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib,sum_range_succ]
  apply le_add_of_le_of_nonneg _ (by unfold energy; positivity)
  refine sum_le_sum fun k hk => ?_
  apply (hband_cost N X (2^k) u hu (by positivity)).trans
  unfold hcost
  push_cast
  exact le_of_eq (by ring)

theorem haar_transfer : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N X L : ℕ) (u C : ℝ),
    1 ≤ u → 0 ≤ C → u^2*X ≤ N →
    windowBound X (C*u^2) → windowBound N (C*u^2) →
    (∑ k ∈ range L, |hband raw N (2^k) - primeHBand N X (2^k)|) ≤
      (24*C+16*D)*(L+1:ℝ)*N*u := by
  obtain ⟨D,hd,t⟩ := tail_bound
  refine ⟨D,hd,?_⟩
  intro N X L u C hu hc scale small full
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  apply (hsum_cost N X L u hu).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (raw_budget N L _ (by positivity) full) (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left (add_le_add (raw_budget X L _ (by positivity) small) (t N L 0))
      (by positivity : (0:ℝ) ≤ 16*u^2))).trans
  have := mul_le_mul_of_nonneg_left scale (show 0 ≤ ((L:ℝ)+1)*C*u^2 by positivity)
  linarith

theorem haar_target : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N X L : ℕ) (u C : ℝ),
    3 ≤ N → 1 ≤ u → 0 ≤ C → u^2*X ≤ N →
    windowBound X (C*u^2) → windowBound N (C*u^2) →
    (∀ m ≤ N, (∑ i ∈ range (m+1), (Chebyshev.psi i - (i:ℝ))^2) ≤ C*N^2) →
    |tri N raw raw - ∑ k ∈ range L, primeHBand N X (2^k)| ≤
      12*N*Real.log N + 7*C*N^2/(2:ℝ)^L + (24*C+16*D)*(L+1:ℝ)*N*u := by
  obtain ⟨D,hd,t⟩ := haar_transfer
  refine ⟨D,hd,?_⟩
  intro N X L u C hn hu hc scale small full cr
  apply (abs_sub_le _ (∑ k ∈ range L, hband raw N (2^k)) _).trans
  rw [← sum_sub_distrib, mul_assoc (7:ℝ) C]
  exact add_le_add (cubic_target N L hn _ cr) ((abs_sum_le_sum_abs _ _).trans (t N X L u C hu hc scale small full))

end
end TriangleSharp
#print axioms TriangleSharp.adjacent
#print axioms TriangleSharp.haar_target
#check TriangleSharp.haar_target
