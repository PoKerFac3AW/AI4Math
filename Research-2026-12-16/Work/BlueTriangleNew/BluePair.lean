import BlueWeightedOverlap
import BlueCenteredPhysical
open Finset BlueWeightedOverlap BlueCenteredPhysical
namespace BluePair
noncomputable section

def w (k n : ℕ) : ℝ := (3/4:ℝ)^((k-n)+(n-k))
theorem geom (m : ℕ) : (∑ i ∈ range m, (3/4:ℝ)^i) ≤ 4 := by
  have h := geom_sum_mul (3/4:ℝ) m
  linarith [show (0:ℝ) ≤ (3/4:ℝ)^m by positivity]

theorem row (m k : ℕ) : ∑ i ∈ range m, w k i ≤ 8 := by
  have hl : (∑ i ∈ (range m).filter (fun i => i ≤ k), w k i) ≤ 4 := by
    let s := (range m).filter (fun i => i ≤ k)
    have hin : Set.InjOn (fun i : ℕ => k-i) s := by
      intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      dsimp at e
      omega
    apply le_trans _ (geom (k+1))
    have sub : s.image (fun i => k-i) ⊆ range (k+1) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by omega)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_image hin]
    exact le_of_eq (sum_congr rfl fun i hi => by simp [w,Nat.sub_eq_zero_of_le (mem_filter.mp hi).2])
  have hr : (∑ i ∈ (range m).filter (fun i => ¬ i ≤ k), w k i) ≤ 4 := by
    let s := (range m).filter (fun i => ¬ i ≤ k)
    have hin : Set.InjOn (fun i : ℕ => i-k) s := by
      intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      dsimp at e
      omega
    apply le_trans _ (geom m)
    have sub : s.image (fun i => i-k) ⊆ range m := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (mem_filter.mp hj).1))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_image hin]
    exact le_of_eq (sum_congr rfl fun i hi => by
      have a := (mem_filter.mp hi).2
      simp [w,Nat.sub_eq_zero_of_le (show k ≤ i by omega)])
  rw [← sum_filter_add_sum_filter_not (range m) (fun i => i ≤ k)]
  linarith

theorem schur (m : ℕ) (A : ℕ → ℝ) :
    (∑ k ∈ range m, (∑ n ∈ range m, w k n * A n)^2) ≤
      64 * ∑ n ∈ range m, A n ^ 2 := by
  have h := kernel_energy (range m) (range m) (fun _ => 1) w A 8
    (by intros; norm_num) (by intros; unfold w; positivity) (fun k _ => row m k)
  simp only [one_mul] at h
  apply h.trans
  calc
    _ ≤ 8 * ∑ i ∈ range m, A i ^ 2 * 8 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [w,add_comm] using row m i
    _ = _ := by rw [← sum_mul]; ring

def Majorant (C : ℝ) (N : ℕ) : Prop :=
  ∃ (L : ℕ) (A : ℕ → ℕ → ℝ), N ≤ 2^L ∧
    (∀ k ∈ range (L+1), energy z0 N (2^k) / (2^k:ℝ) ≤
      ∑ j ∈ range (L+1), (∑ n ∈ range (L+1), w k n * A j n)^2) ∧
    (∑ j ∈ range (L+1), ∑ n ∈ range (L+1), A j n ^ 2) ≤
      C*N*(Real.log N)^2

theorem triangle (N : ℕ) (C : ℝ) (H : Majorant C N) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z0 a * z0 b| ≤
      (64*C)*N*(Real.log N)^2 := by
  obtain ⟨L,A,hL,hs,hA⟩ := H
  apply (bound z0 N L hL).trans
  apply (sum_le_sum hs).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j _ => schur (L+1) (A j))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 64)).trans
  exact le_of_eq (by ring)

theorem rh_pair_bridge (input : RiemannHypothesis → ∃ C : ℝ, 0<C ∧
    ∀ N : ℕ, 2 ≤ N → Majorant C N) :
    RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2 ≤ N →
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
      (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
      C*N*(Real.log N)^2 := by
  intro rh
  obtain ⟨C,hc,h⟩ := input rh
  exact ⟨64*C,by positivity,fun N hn => triangle N C (h N hn)⟩
end
end BluePair
#print axioms BluePair.schur
#print axioms BluePair.triangle
#print axioms BluePair.rh_pair_bridge
