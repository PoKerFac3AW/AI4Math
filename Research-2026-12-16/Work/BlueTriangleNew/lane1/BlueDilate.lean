import BlueMobius
import BlueHaarDyadic
open Finset TriangleSharp BlueCenteredPhysical
namespace BlueMobius
noncomputable section

def expandK (k : ℕ) (g : ℕ → ℝ) (i : ℕ) := if k ∣ i then g (i/k) else 0

lemma window_sparse (k i h : ℕ) (g : ℕ → ℝ) (hk : 0 < k) :
    boxW (expandK k g) h i = ∑ a ∈ Icc 1 (i/k), if i < k*a+h then g a else 0 := by
  let f (n : ℕ) := if i < n+h then g (n/k) else 0
  calc
    _ = ∑ n ∈ (Icc 1 i).filter (fun n => k∣n), f n := by
      rw [boxW,win,sum_filter]
      refine sum_congr rfl fun n hn => ?_
      simp [f,expandK,(mem_Icc.mp hn).2]
      split_ifs <;> rfl
    _ = _ := by rw [← mult_index i k hk f];simp [f,Nat.mul_div_cancel_left _ hk]

lemma window_error (k N i h j t : ℕ) (g : ℕ → ℝ) (hk : 0 < k)
    (hi : i ≤ N) (lo : k*j ≤ h) (up : h ≤ k*(j+t)) (hg : ∀ n ∈ Icc 1 (N/k), |g n| ≤ 1) :
    |boxW (expandK k g) h i - boxW g j (i/k)| ≤ t := by
  rw [window_sparse k i h g hk,boxW,win,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let S := (Icc 1 (i/k)).filter (fun a => a+j ≤ i/k ∧ i/k < a+j+t)
  have cs : S.card ≤ t := by
    have z : S.image (fun a => a+j) ⊆ Ioc (i/k-t) (i/k) := by
      intro m hm
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
      obtain ⟨b,c,d⟩ := mem_filter.mp ha
      have := mem_Icc.mp b
      rw [mem_Ioc];omega
    have c := card_le_card z
    rw [card_image_of_injective _ (fun a b e => Nat.add_right_cancel e),Nat.card_Ioc] at c
    omega
  calc
    _ ≤ ∑ _a ∈ S, (1:ℝ) := by
      unfold S
      rw [sum_filter]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_Icc.mp ha
      have w := hg a (mem_Icc.mpr ⟨ha'.1,ha'.2.trans (Nat.div_le_div_right hi)⟩)
      have e : i/k < a+j → i < k*a+h := by
        intro e
        have b := (Nat.div_lt_iff_lt_mul hk).mp e
        rw [mul_comm (a+j),mul_add] at b
        omega
      have f : i < k*a+h → i/k < a+j+t := by
        intro f
        rw [Nat.div_lt_iff_lt_mul hk,mul_comm (a+j+t),add_assoc,mul_add]
        omega
      split_ifs <;> first | omega | simpa using w | simp
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one];exact_mod_cast cs

lemma haar_as_box (f : ℕ → ℝ) (h i : ℕ) :
    haar f h i = 2*boxW f h i - boxW f (2*h) i := by
  have w := win_twice f i h i
  rw [box_eq f i (2*h) i le_rfl,box_eq f i h i le_rfl,box_eq f i h (i-h) (by omega)] at w
  rw [haar,w];ring

lemma dilate_exact (k i j : ℕ) (g : ℕ → ℝ) (hk : 0 < k) :
    haar (expandK k g) (k*j) i = haar g j (i/k) := by
  have z (m : ℕ) : boxW (expandK k g) (k*m) i = boxW g m (i/k) := by
    rw [window_sparse k i _ _ hk,boxW,win]
    refine sum_congr rfl fun a ha => ?_
    simp only [(mem_Icc.mp ha).2,true_and,Nat.div_lt_iff_lt_mul hk,add_mul,mul_comm a k,mul_comm m k]
  rw [haar_as_box,haar_as_box,z,mul_left_comm 2 k,z]

lemma sparse_power (k N : ℕ) (f : ℕ → ℝ) (hk : 0 < k) :
    (∑ i ∈ range (N+1), f (i/k)^2) ≤ k*power2 f N := by
  have e : ∀ i ∈ range (N+1), i/k ∈ range (N+1) := fun i hi =>
    mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (mem_range.mp hi))
  rw [← sum_fiberwise_of_maps_to e,power2,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have sub : (range (N+1)).filter (fun i => i/k=j) ⊆ Ico (j*k) (j*k+k) := by
    intro i hi
    have u := (mem_filter.mp hi).2
    rw [mem_Ico,← u]
    exact ⟨Nat.div_mul_le_self i k,by
      have v := Nat.lt_mul_div_succ i hk
      rwa [mul_add,mul_one,mul_comm k] at v⟩
  have b := card_le_card sub
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at b
  calc
    _ = ∑ _i ∈ (range (N+1)).filter (fun i => i/k=j), f j^2 :=
      sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (sq_nonneg _)

theorem dilate_power (k N h : ℕ) (g : ℕ → ℝ) (hk : 0 < k) (hg : ∀ i ∈ Icc 1 (N/k), |g i| ≤ 1) :
    power2 (haar (fun i => if k∣i then g (i/k) else 0) h) N ≤
      2*k*power2 (haar g (h/k)) N + 32*N := by
  have a : k*(h/k) ≤ h := Nat.mul_div_le h k
  have b := (Nat.lt_mul_div_succ h hk).le
  let f := haar (expandK k g) h
  let v := haar g (h/k)
  have z (i : ℕ) (hi : i ≤ N) : |f i - v (i/k)| ≤ 4 := by
    have c := abs_le.mp (window_error k N i h (h/k) 1 g hk hi a b hg)
    have d := abs_le.mp (window_error k N i (2*h) (2*(h/k)) 2 g hk hi
      (by nlinarith) (by rw [show 2*(h/k)+2=2*(h/k+1) by omega];nlinarith) hg)
    unfold f v
    rw [haar_as_box,haar_as_box,abs_le]
    norm_num at c d
    constructor <;>linarith
  change power2 f N ≤ 2*k*power2 v N + 32*N
  calc
    _ ≤ ∑ i ∈ range (N+1), (2*(v (i/k))^2+(if i=0 then 0 else 32)) := by
      refine sum_le_sum fun i hi => ?_
      by_cases w : i=0
      · subst i; simp [f,v,haar,boxW,win]
      rw [ite_eq_right w]
      have u := pow_le_pow_left₀ (abs_nonneg _) (z i (Nat.le_of_lt_succ (mem_range.mp hi))) 2
      rw [sq_abs] at u
      nlinarith [sq_nonneg (f i-2*v (i/k))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      have w : (∑ i ∈ range (N+1), if i=0 then (0:ℝ) else 32) = 32*N := by
        rw [sum_range_succ'];simp [mul_comm]
      linarith [sparse_power k N v hk]
end
end BlueMobius
#print axioms BlueMobius.dilate_exact
#print axioms BlueMobius.dilate_power