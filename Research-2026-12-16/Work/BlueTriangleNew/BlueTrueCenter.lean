import BlueTruePrefix
open Finset MGWLS BluePrefixRecovery BlueShortBudget BlueExactWindow BlueCellAccounting
namespace BlueTruePrefix
noncomputable section
set_option maxHeartbeats 1500000

def diff (i h : ℕ) := err i - err ((i-h:ℕ):ℝ)

lemma edges (f : ℕ → ℝ) (X h : ℕ) (hh : h ≤ X) :
    ∑ i ∈ Ico X (2*X), (f i - f (i-h)) =
       (∑ i ∈ Ico (2*X-h) (2*X), f i) - ∑ i ∈ Ico (X-h) X, f i := by
  have he : (∑ i ∈ Ico X (2*X), f (i-h)) = ∑ i ∈ Ico (X-h) (2*X-h), f i := by
    apply sum_bij' (fun i _ => i-h) (fun i _ => i+h)
    · intro i hi;simp at hi ⊢;omega
    · intro i hi;simp at hi ⊢;omega
    · intro i hi;simp at hi;omega
    · intro i hi;omega
    · intro i hi;rfl
  rw [sum_sub_distrib,he]
  linarith [sum_Ico_consecutive f (show X-h ≤ X by omega) (show X ≤ 2*X-h by omega),
    sum_Ico_consecutive f (show X ≤ 2*X-h by omega) (show 2*X-h ≤ 2*X by omega)]

lemma edge (X h b : ℕ) (hb : b ≤ X) :
    (∑ i ∈ Ico (b-h) b, err i)^2 ≤ h * P X := by
  let U := Ico (b-h) b
  have hc : (U.card:ℝ) ≤ h := by
    apply Nat.cast_le.mpr;unfold U;rw [Nat.card_Ico];omega
  have hs : U ⊆ range X := by
    intro i hi;rw [mem_range];have := mem_Ico.mp hi;omega
  have he := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun i => err i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul hc (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

lemma diff_bound (j h : ℕ) (hh : h ≤ 2^j) :
    (∑ i ∈ block j, diff i h)^2 ≤ 4*h*P (2^(j+1)) := by
  unfold block diff
  rw [pow_succ' (2:ℕ) j,edges (fun i => err i) _ _ hh]
  have h1 := edge (2*2^j) h (2*2^j) le_rfl
  have h2 := edge (2*2^j) h (2^j) (by omega)
  nlinarith [sq_nonneg ((∑ i ∈ Ico (2*2^j-h) (2*2^j), err i) +
    ∑ i ∈ Ico (2^j-h) (2^j), err i)]

def shiftedCost (j m : ℕ) (c : ℝ) :=
  (∑ i ∈ block j, (diff i (2^m)-c)^2)/(2:ℝ)^m/(2:ℝ)^j

lemma centering (j m : ℕ) (hm : m < j) (c K : ℝ) (hk : P (2^(j+1)) ≤ K*((2:ℝ)^j)^2) :
    cost j m ≤ shiftedCost j m c + 4*K := by
  let s := ∑ i ∈ block j, diff i (2^m)
  have he : ∑ i ∈ block j, (diff i (2^m)-c)^2 = B (2^m) j - 2*c*s + (2:ℝ)^j*c^2 := by
    have hc : (block j).card = 2^j := by unfold block;rw [Nat.card_Ico,pow_succ'];omega
    simp_rw [show ∀ x : ℝ, (x-c)^2 = x^2-2*c*x+c^2 by intro x;ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have hs : s^2 ≤ 4*(2:ℝ)^m*(K*((2:ℝ)^j)^2) := by
    have h := diff_bound j (2^m) (Nat.pow_le_pow_right (by decide) hm.le)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left hk (by positivity))
  unfold cost shiftedCost
  rw [he,← sub_le_iff_le_add',← sub_div,← sub_div,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^j by positivity)
  linarith [sq_nonneg (s-c*2^j)]

theorem recenter (hRH : RHyp) : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ c : ℕ → ℝ,
    short j ≤ (∑ m ∈ range j, shiftedCost j m (c m)) + K*j := by
  obtain ⟨K,hk,h⟩ := prefix_estimate hRH
  refine ⟨4*K,by positivity,?_⟩
  intro j c
  refine (sum_le_sum (s := range j) (fun m hm =>
    centering j m (mem_range.mp hm) (c m) K (h j))).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm (j:ℝ)]

theorem triangle_free (hRH : RHyp) (A : ℝ) (ha : 0 < A)
    (hl : ∀ j : ℕ, ∃ c : ℕ → ℝ, ∑ m ∈ range j, shiftedCost j m (c m) ≤ A*((j:ℝ)+1)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 := by
  obtain ⟨K,hk,h⟩ := recenter hRH
  refine ⟨164352*(A+K+1),by positivity, BlueUniformShort.triangle_log _ (by linarith) ?_⟩
  intro j
  obtain ⟨c,hc⟩ := hl j
  have hp : (j:ℝ) ≤ ((j:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  linarith [h j c,mul_le_mul_of_nonneg_left hp hk.le,sq_nonneg ((j:ℝ)+1)]

#print axioms centering
#print axioms recenter
#print axioms triangle_free
end
end BlueTruePrefix
