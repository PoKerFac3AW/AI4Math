import BlueNormalizedWindows
open Finset BlueCenteredPhysical
namespace BlueMaximalBridge
noncomputable section
set_option maxHeartbeats 1100000

def total (e : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (2:ℝ)^j * (e j + ((j:ℝ)+1)^2)

def fee (e : ℕ → ℝ) (k : ℕ) :=
  total e k / ((2:ℝ)^k*((k:ℝ)+1)^2)

lemma total_nn (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (k : ℕ) :
    0 ≤ total e k := sum_nonneg fun j _ => mul_nonneg (by positivity) (add_nonneg (he _) (sq_nonneg _))

lemma fee_step (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (k : ℕ) :
    fee e (k+1) ≤ fee e k/2 + (e (k+1)/(((k+1:ℕ):ℝ)+1)^2 + 1) := by
  have hd : ((k:ℝ)+1)^2 ≤ (((k+1:ℕ):ℝ)+1)^2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold fee
  rw [show total e (k+1) = total e k + (2:ℝ)^(k+1) *
    (e (k+1) + (((k+1:ℕ):ℝ)+1)^2) from sum_range_succ _ _, add_div]
  apply add_le_add
  · rw [show total e k / ((2:ℝ)^k*((k:ℝ)+1)^2) / 2 =
        total e k / ((2:ℝ)^k*((k:ℝ)+1)^2*2) by field_simp]
    apply div_le_div_of_nonneg_left (total_nn e he k) (by positivity)
    rw [pow_succ (2:ℝ) k]
    nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^k)]
  · exact le_of_eq (by field_simp)

lemma fee_sum (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (J : ℕ) :
    (∑ k ∈ range (J+1), fee e k) ≤ 2 * ∑ k ∈ range (J+1), (e k / ((k:ℝ)+1)^2 + 1) := by
  suffices h : (∑ k ∈ range (J+1), fee e k) + fee e J ≤
       2 * ∑ k ∈ range (J+1), (e k / ((k:ℝ)+1)^2 + 1) by
    exact (le_add_of_nonneg_right (div_nonneg (total_nn e he J) (by positivity))).trans h
  induction J with
  | zero => simp [fee,total]; ring_nf; exact le_rfl
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ (f := fun k => e k / ((k:ℝ)+1)^2 + 1)]
    linarith [fee_step e he J]

def Matrix (e : ℕ → ℝ) (D : ℝ) (k N : ℕ) : Prop :=
  ∃ A : ℕ → ℕ → ℝ,
    (∀ m ∈ range (k+1), energy z0 N (2^m) / (2^m:ℝ) ≤
      ∑ j ∈ range (k+1), (∑ n ∈ range (k+1), BluePair.w m n * A j n)^2) ∧
    ∀ j ∈ range (k+1), (∑ n ∈ range (k+1), A j n ^ 2) ≤
      D*((2:ℝ)^j*(e j + ((j:ℝ)+1)^2))

def triangle (N : ℕ) := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z0 a * z0 b

lemma bound_matrix (e : ℕ → ℝ) (D : ℝ) (k N : ℕ) (hN : N ≤ 2^k)
    (h : Matrix e D k N) : |triangle N| ≤ 64*D*total e k := by
  obtain ⟨A,h1,h2⟩ := h
  apply (BlueCenteredPhysical.bound z0 N k hN).trans
  apply (sum_le_sum h1).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j _ => BluePair.schur (k+1) (A j))).trans
  rw [← mul_sum, mul_assoc, total]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  exact sum_le_sum h2
end
end BlueMaximalBridge
#print axioms BlueMaximalBridge.bound_matrix
#print axioms BlueMaximalBridge.fee_sum
