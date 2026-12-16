import BlueExactWindow
open Finset
namespace BlueLogEdges
noncomputable section

def delta (X : ℕ) : ℝ := 1 / (16 * (X:ℝ))
lemma delta_pos {X : ℕ} (h : 0 < X) : 0 < delta X := by unfold delta; positivity

lemma left (X i n : ℕ) (hi : i < 2*X) (hn : 1 ≤ n) (hni : n ≤ i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    Real.log n - Real.log (i+u) ≤ -delta X := by
  have hX : 0 < X := by omega
  have h1 : (i:ℝ)+1 ≤ 2*X := by exact_mod_cast (show i+1 ≤ 2*X by omega)
  have h2 : (n:ℝ) ≤ i := by exact_mod_cast hni
  have h3 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < (i:ℝ)+u := by linarith
  rw [← Real.log_div h3.ne' hx.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h3 hx)).trans
  unfold delta
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ)+1/4 ≤ i+u by linarith)
    (Nat.cast_nonneg (α := ℝ) X)]

lemma right (X i n : ℕ) (hi : i < 2*X) (hni : i < n)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    delta X ≤ Real.log n - Real.log (i+u) := by
  have hX : 0 < X := by omega
  have h1 : (i:ℝ)+1 ≤ 2*X := by exact_mod_cast (show i+1 ≤ 2*X by omega)
  have h2 : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
  have h3 : 0 < (i:ℝ)+1 := by positivity
  have hx : 0 < (i:ℝ)+u := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have h4 := Real.log_le_sub_one_of_pos (div_pos hx h3)
  rw [Real.log_div hx.ne' h3.ne'] at h4
  have hb : ((i:ℝ)+u) / (i+1) - 1 ≤ -delta X := by
    unfold delta
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) X)]
  linarith [Real.log_le_log h3 h2]

lemma edge_pos (X i : ℕ) (hi : i < 2*X) (hi0 : 1 ≤ i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) : 0 < Real.log (i+u)-delta X := by
  have hX : 0 < X := by omega
  have h : (1:ℝ) ≤ i := by exact_mod_cast hi0
  have h' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hd : delta X ≤ 1/16 := by
    unfold delta
    apply (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have he := Real.log_le_log (by norm_num : (0:ℝ)< 5/4) (show 5/4 ≤ (i:ℝ)+u by linarith)
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< (5/4)⁻¹)
  rw [Real.log_inv] at hb
  linarith

end
end BlueLogEdges
#print axioms BlueLogEdges.left
#print axioms BlueLogEdges.right
