import BlueShiftAverage
import BlueUniformShort
open ArithmeticFunction Finset BlueExactWindow BlueCenteredPhysical
namespace BluePrimeWindow
noncomputable section
set_option maxHeartbeats 1200000

def cross (h n : ℕ) : ℝ :=
  ∑ k ∈ range h, vonMangoldt n * vonMangoldt (n+(k+1))

def charge (h n : ℕ) := vonMangoldt n ^ 2 + 2*cross h n

lemma charge_nn (h n : ℕ) : 0 ≤ charge h n :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))

lemma one_row (i h : ℕ) (hh : h ≤ i) :
    (err i - err ((i-h:ℕ):ℝ))^2 ≤ (h:ℝ)^2 + ∑ n ∈ Ioc (i-h) i, charge h n := by
  let s := Ioc (i-h) i
  let f := fun n m : ℕ => vonMangoldt n * vonMangoldt m
  have hf (n m : ℕ) : 0 ≤ f n m := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hr (n : ℕ) (hn : n ∈ s) :
      (∑ m ∈ s, if n < m then f n m else 0) ≤ cross h n := by
    rw [← sum_filter]
    let A := s.filter fun m => n < m
    let g := fun m => m-(n+1)
    have hi : Set.InjOn g A := by
      intro a ha b hb he
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp hb).2
      unfold g at he
      omega
    have hs : A.image g ⊆ range h := by
      intro k hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      have h1 := (mem_Ioc.mp (mem_filter.mp hm).1).2
      have h2 := (mem_Ioc.mp hn).1
      have h4 := (mem_filter.mp hm).2
      unfold g; rw [mem_range]; omega
    unfold cross
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg
      vonMangoldt_nonneg vonMangoldt_nonneg))
    rw [sum_image hi]
    apply le_of_eq; apply sum_congr rfl
    intro m hm
    have := (mem_filter.mp hm).2
    rw [show n+(g m+1) = m by unfold g; omega]
  have hr' := sum_le_sum hr
  have hs : (∑ n ∈ s, vonMangoldt n)^2 ≤ ∑ n ∈ s, charge h n := by
    have he : (∑ n ∈ s, vonMangoldt n)^2 =
        (∑ n ∈ s, vonMangoldt n ^ 2) +
         2*(∑ n ∈ s, ∑ m ∈ s, if n < m then f n m else 0) := by
      rw [sq,sum_mul_sum,two_mul]
      conv_rhs =>
        rhs
        rhs
        rw [sum_comm]
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      have hd : vonMangoldt n ^ 2 = ∑ m ∈ s, if n = m then vonMangoldt n ^ 2 else 0 := by simp [hn]
      rw [← sum_add_distrib,hd,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      unfold f
      rcases lt_trichotomy n m with h1|h1|h1
      · simp [h1,h1.not_gt,h1.ne,h1.ne']
      · subst m; simp [sq]
      · simp [h1,h1.not_gt,h1.ne,h1.ne',mul_comm]
    rw [he]
    unfold charge
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' (by norm_num))
  rw [← window_psi i i h le_rfl,winprefix i i h le_rfl]
  unfold z0
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc, Nat.sub_sub_self hh,nsmul_eq_mul,mul_one]
  change ((∑ n ∈ s, vonMangoldt n) - (h:ℝ))^2 ≤ (h:ℝ)^2 + ∑ n ∈ s, charge h n
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sum_nonneg (s := s)
    (fun n _ => vonMangoldt_nonneg (n := n)))]

#print axioms one_row
end
end BluePrimeWindow

