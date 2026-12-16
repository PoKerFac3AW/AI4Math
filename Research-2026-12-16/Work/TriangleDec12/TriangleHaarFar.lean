import TriangleHaarSparse
open Finset
namespace TriangleSharp
noncomputable section

def gapH (N : ℕ) := ⌊(Real.log N)^2⌋₊
def closeH (N m : ℕ) := zone m (gapH N) (1,1)
def DistinctHaarBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |farSum N L (closeH N)| ≤ K*N*(Real.log N)^2

lemma kept_iff (N X M d e i : ℕ) (hd : d < X) (he : e < X) (hi : i ∈ active X M) :
    i ∈ active X M \ strip X M d e (closeH N) ↔
      i-d + gapH N < M-i-e ∨ M-i-e + gapH N < i-d := by
  have a := (mem_filter.mp hi).2
  simp only [mem_sdiff,strip,mem_filter,hi,true_and,closeH,zone,mem_Ioc,one_mul]
  omega

theorem near_bound (N L : ℕ) (hn : 3 ≤ N) (a : admissible N L) :
    |remainderH N L - farSum N L (closeH N)| ≤ 7*N*(Real.log N)^2 := by
  apply sparse_cost N L (2*gapH N+1) _ a (fun m => zone_card _ _ (1,1) (by decide))
  unfold gapH
  push_cast
  linarith [Nat.floor_le (sq_nonneg (Real.log N)),BlueCenteredPhysical.log_lower N (by omega)]

theorem remove_close : PrimeHaarBound ↔ DistinctHaarBound := by
  constructor
  · rintro ⟨K,hk,h⟩
    refine ⟨K+7,by positivity,?_⟩
    intro N L hn a
    have b := abs_le.mp (h N L hn a)
    have c := abs_le.mp (near_bound N L hn a)
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨K,hk,h⟩
    refine ⟨K+7,by positivity,?_⟩
    intro N L hn a
    have b := abs_le.mp (h N L hn a)
    have c := abs_le.mp (near_bound N L hn a)
    rw [abs_le]; constructor <;> linarith

theorem rh_far_iff (input : RiemannHypothesis → ∃ C, 0 ≤ C ∧ SelbergInput C) :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → DistinctHaarBound) := by
  rw [rh_haar_iff input,remove_close]
end
end TriangleSharp
#print axioms TriangleSharp.kept_iff
#print axioms TriangleSharp.rh_far_iff
#check TriangleSharp.rh_far_iff
#print TriangleSharp.DistinctHaarBound
#print TriangleSharp.SelbergInput
