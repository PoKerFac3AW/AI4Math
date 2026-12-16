import BlueDropPrefix
open Finset BlueDropPrefix BlueExplicitMatrix BlueLayerCut BlueShortBudget BlueCellAccounting
namespace BlueLateMatrix
noncomputable section
set_option maxHeartbeats 1200000

lemma square (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (hd : 0 < D)
    (j n : ℕ) (hn : n ≤ j) :
    row s x D j n ^ 2 = D*(2:ℝ)^j*
      (component s x j (j-n) + 1 + if n=0 then ((j:ℝ)+1)^2 else 0) := by
  rw [BlueExplicitMatrix.row,ite_eq_left hn,Real.sq_sqrt]
  have hp := component_nn s x j (j-n)
  split <;> positivity

lemma near_sq (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D A : ℝ) (hd : 0 < D) (ha : 0 ≤ A)
    (j k : ℕ) (hl : ∀ t : ℕ, component s x j t ≤ A*((t:ℝ)+1)^2) :
    ∀ n ∈ near j k, row s x D j n ^ 2 ≤ D*(2:ℝ)^j*((A+2)*((j:ℝ)+1)^2) := by
  intro n hn
  have h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
  rw [square s x D hd j n h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu : (((j-n:ℕ):ℝ)+1)^2 ≤ ((j:ℝ)+1)^2 := by
    have : ((j-n:ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le j n)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left this _) 2
  have hv := (hl (j-n)).trans (mul_le_mul_of_nonneg_left hu ha)
  split <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma far_sq (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D A B : ℝ) (hd : 0 < D) (ha : 0 ≤ A)
    (j k : ℕ) (hk : Covers j k)
    (hl : ∀ t : ℕ, component s x j t ≤ A*((t:ℝ)+1)^2)
    (hm : (∑ t ∈ middle j, component s x j t) ≤ B*((j:ℝ)+1)^2) :
    (∑ n ∈ far j k, row s x D j n ^ 2) ≤ D*(2:ℝ)^j*((A+B+1)*((j:ℝ)+1)^2) := by
  have h1 : (∑ t ∈ low j, component s x j t) ≤ A*((j:ℝ)+1)^2 := by
    refine (sum_le_sum (s:=low j) (fun t _ => hl t)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (low_bound j) ha
  have h2 := back j k hk (component s x j) (component_nn s x j)
  have h3 := card_le_card (show far j k ⊆ range (j+1) from filter_subset _ _)
  rw [card_range] at h3
  have h4 : ((far j k).card:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast h3
  calc
    _ = D*(2:ℝ)^j * ∑ n ∈ far j k, (component s x j (j-n)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      obtain ⟨h,hk'⟩ := mem_filter.mp hn
      rw [square s x D hd j n (Nat.le_of_lt_succ (mem_range.mp h)),
        ite_eq_right (by omega : n ≠ 0),add_zero]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]

def LocalAfter (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (j k : ℕ) :=
  ∀ m : ℕ, k < m → m < j →
    BlueCellAccounting.B (2^m) j / (2:ℝ)^m ≤
      (∑ n ∈ range (j+1), BluePair.w m n * row s x D j n)^2

theorem late_cost (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D A B : ℝ) (hd : 0 < D) (ha : 0 ≤ A)
    (j k : ℕ) (hk : Covers j k)
    (hl : ∀ t : ℕ, component s x j t ≤ A*((t:ℝ)+1)^2)
    (hm : (∑ t ∈ middle j, component s x j t) ≤ B*((j:ℝ)+1)^2)
    (hp : LocalAfter s x D j k) :
    (∑ m ∈ late j k, cost j m) ≤
      (512*D*(A+2)+64*D*(A+B+1))*((j:ℝ)+1)^2 := by
  unfold cost
  rw [← sum_div, div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)]
  refine (sum_le_sum (s:=late j k) (fun m hm => hp m (mem_filter.mp hm).2
    (mem_range.mp (mem_filter.mp hm).1))).trans ?_
  refine (cut_schur j k (row s x D j) (D*(2:ℝ)^j*((A+2)*((j:ℝ)+1)^2)) (by positivity) (near_sq s x D A hd ha j k hl)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (far_sq s x D A B hd ha j k hk hl hm)
    (by norm_num : (0:ℝ) ≤ 64))).trans ?_
  exact le_of_eq (by ring)

end
end BlueLateMatrix
#print axioms BlueLateMatrix.late_cost
