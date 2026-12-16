import BlueCentralBridge
open Finset BluePair BlueLayerCut
namespace BlueDropPrefix
noncomputable section
set_option maxHeartbeats 900000

def late (j k : ℕ) := (range j).filter fun m => k < m
def near (j k : ℕ) := (range (j+1)).filter fun n => n ≤ k
def far (j k : ℕ) := (range (j+1)).filter fun n => ¬ n ≤ k

lemma pos (i n : ℕ) : 0 ≤ w i n := by unfold w; positivity

lemma col (j k n : ℕ) : (∑ m ∈ late j k, w m n) ≤ 8 := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pos _ _)).trans ?_
  simpa only [w,add_comm] using BluePair.row j n

lemma cross (j k n : ℕ) (hn : n ≤ k) :
    (∑ m ∈ late j k, w m n) ≤ 8*w k n := by
  have he : (∑ m ∈ late j k, w m n) = (∑ m ∈ late j k, w m k)*w k n := by
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have h := (mem_filter.mp hm).2
    unfold w
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  exact mul_le_mul_of_nonneg_right (col j k k) (pos k n)

lemma cut_schur (j k : ℕ) (v : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hb : ∀ n ∈ near j k, (v n)^2 ≤ A) :
    (∑ m ∈ late j k, (∑ n ∈ range (j+1), w m n * v n)^2) ≤
      512*A + 64*(∑ n ∈ far j k, (v n)^2) := by
  let g (n : ℕ) := (v n)^2 * ∑ m ∈ late j k, w m n
  have h := BlueWeightedOverlap.kernel_energy (range (j+1)) (late j k) (fun _ => 1) w v 8
    (by intros; norm_num) (fun m _ n _ => pos _ _) (fun m _ => BluePair.row _ _)
  simp only [one_mul] at h
  have hx : (∑ n ∈ near j k, g n) ≤ 64*A := by
    have hz : (∑ n ∈ near j k, w k n) ≤ 8 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pos _ _)).trans (BluePair.row _ _)
    calc
      _ ≤ ∑ n ∈ near j k, A*(8*w k n) := by
        apply sum_le_sum
        intro n hn
        exact mul_le_mul (hb n hn) (cross j k n (mem_filter.mp hn).2)
          (sum_nonneg fun _ _ => pos _ _) ha
      _ ≤ _ := by rw [← mul_sum,← mul_sum]; nlinarith
  have hy : (∑ n ∈ far j k, g n) ≤ 8*(∑ n ∈ far j k, (v n)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (col _ _ _) (sq_nonneg _)
  have hz : (∑ n ∈ near j k, g n) + (∑ n ∈ far j k, g n) = ∑ n ∈ range (j+1), g n :=
    sum_filter_add_sum_filter_not _ _ _
  refine h.trans ?_
  change 8 * (∑ n ∈ range (j+1), g n) ≤ _
  linarith

def Covers (j k : ℕ) :=
  ∀ n : ℕ, n ≤ j → (2:ℝ)^n ≤ (Real.log 2*((j:ℝ)+1))^2 → n ≤ k

lemma back (j k : ℕ) (hk : Covers j k) (d : ℕ → ℝ) (hn : ∀ t, 0 ≤ d t) :
    (∑ n ∈ far j k, d (j-n)) ≤ (∑ t ∈ low j, d t) + ∑ t ∈ middle j, d t := by
  let s := (far j k).image (fun n => j-n)
  have hi : Set.InjOn (fun n : ℕ => j-n) (far j k) := by
    intro n h1 m h2 he
    have a := mem_range.mp (mem_filter.mp h1).1
    have b := mem_range.mp (mem_filter.mp h2).1
    dsimp at he
    omega
  have hs : s ⊆ low j ∪ middle j := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hn,hk'⟩ := mem_filter.mp hn
    have hl := Nat.le_of_lt_succ (mem_range.mp hn)
    have hr : j-n ∈ range (j+1) := mem_range.mpr (by omega)
    by_cases hh : (((j-n:ℕ):ℝ)+1)^3 ≤ ((j:ℝ)+1)^2
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hh⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hr,hh⟩,?_⟩
      rw [Nat.sub_sub_self hl]
      exact fun h => hk' (hk n hl h)
  have he : (∑ n ∈ far j k, d (j-n)) = ∑ t ∈ s, d t := (sum_image hi).symm
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hn _)).trans ?_
  rw [sum_union]
  exact disjoint_left.mpr fun t ha hb => (mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).2
end
end BlueDropPrefix
#print axioms BlueDropPrefix.cut_schur
#print axioms BlueDropPrefix.back
