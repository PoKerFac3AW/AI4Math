import BlueCellAccounting
open Finset BlueExactWindow BlueCellAccounting
namespace BluePrefixRecovery
noncomputable section
set_option maxHeartbeats 800000

def P (n : ℕ) := ∑ i ∈ range n, (err (i:ℝ))^2
lemma P_nn (n : ℕ) : 0 ≤ P n := sum_nonneg fun _ _ => sq_nonneg _
lemma B_nn (j h : ℕ) : 0 ≤ B h j := sum_nonneg fun _ _ => sq_nonneg _

lemma step (j R : ℕ) (hl : 2*2^j ≤ R) (hr : R ≤ 4*2^j) :
    P R ≤ P (2*2^j) + 9*B (2^j) (j+1) + (9/8)*P (R-2^j) := by
  let d := 2^j
  let s := Ico (2*d) R
  have hs : s ⊆ block (j+1) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    simp only [block,mem_Ico,pow_succ]
    unfold d at h1
    omega
  have hin : Set.InjOn (fun i : ℕ => i-d) s := by
    intro i hi u hu heq
    have h₁ := (mem_Ico.mp hi).1
    have h₂ := (mem_Ico.mp hu).1
    dsimp at heq
    omega
  have hs' : s.image (fun i => i-d) ⊆ range (R-d) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hu
    exact mem_range.mpr (by omega)
  have ha : (∑ i ∈ s, (err ((i-d:ℕ):ℝ))^2) ≤ P (R-d) := by
    unfold P
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _))
    rw [sum_image hin]
  have hb : (∑ i ∈ s, (err (i:ℝ)-err ((i-d:ℕ):ℝ))^2) ≤ B d (j+1) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hc : (∑ i ∈ s, (err (i:ℝ))^2) ≤
      9 * (∑ i ∈ s, (err (i:ℝ)-err ((i-d:ℕ):ℝ))^2) +
      (9/8)*(∑ i ∈ s, (err ((i-d:ℕ):ℝ))^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    nlinarith [sq_nonneg (8 * err (i:ℝ) - 9 * err ((i-d:ℕ):ℝ))]
  have he : P R = P (2*d) + ∑ i ∈ s, (err (i:ℝ))^2 := by
    unfold P s
    exact (sum_range_add_sum_Ico _ hl).symm
  change P R ≤ P (2*d) + 9*B d (j+1) + (9/8)*P (R-d)
  linarith

theorem recover (j : ℕ) :
    P (2^(j+1+1)) ≤ (7/2) * P (2^(j+1)) + 20*B (2^j) (j+1) := by
  have ha := step j (3*2^j) (by omega) (by omega)
  have hb := step j (4*2^j) (by omega) le_rfl
  rw [show 3*2^j-2^j=2*2^j by omega] at ha
  rw [show 4*2^j-2^j=3*2^j by omega] at hb
  rw [show 2^(j+1+1) = 4*2^j by ring, show 2^(j+1) = 2*2^j by ring]
  linarith [P_nn (2*2^j),B_nn (j+1) (2^j)]

def F (j : ℕ) := P (2^(j+1)) / ((2:ℝ)^j)^2
def A (j : ℕ) := B (2^j) (j+1) / ((2:ℝ)^(j+1))^2

theorem contracted (j : ℕ) : F (j+1) ≤ (7/8)*F j + 20*A j := by
  unfold F A
  rw [pow_succ (2:ℝ) j]
  field_simp
  linarith [recover j]
end
end BluePrefixRecovery
#print axioms BluePrefixRecovery.contracted
