import Mathlib

open Finset
namespace BlueTranslationRank
variable {G I : Type*} [Fintype G] [AddCommGroup G] [Fintype I]

noncomputable def corr (f : G → ℝ) (k : G) : ℝ :=
  ∑ x, f x * f (x + k)

noncomputable def kernel (f : G → ℝ) (a : I → G) (s t : G) : ℝ :=
  ∑ i, f (s - a i) * f (t - a i)

theorem translate (f : G → ℝ) (a b : G) :
    (∑ x, f (x-a) * f (x-b)) = corr f (a-b) := by
  unfold corr
  apply Fintype.sum_equiv (Equiv.subRight a)
  intro x
  change f (x-a) * f (x-b) = f (x-a) * f (x-a + (a-b))
  rw [show x-a+(a-b)=x-b by abel]

theorem diagonal (f : G → ℝ) (a : I → G) (k : G) :
    (∑ s, kernel f a s (s+k)) = (Fintype.card I : ℝ) * corr f k := by
  unfold kernel
  rw [sum_comm]
  have h (i : I) : (∑ s, f (s-a i) * f (s+k-a i)) = corr f k := by
    unfold corr
    apply Fintype.sum_equiv (Equiv.subRight (a i))
    intro x
    change f (x-a i) * f (x+k-a i) = f (x-a i) * f (x-a i+k)
    rw [show x+k-a i=x-a i+k by abel]
  simp [h, nsmul_eq_mul]

theorem gram (f : G → ℝ) (a : I → G) :
    (∑ s, ∑ t, kernel f a s t ^ 2) =
      ∑ i, ∑ j, corr f (a i - a j) ^ 2 := by
  unfold kernel
  simp only [sq, sum_mul, mul_sum]
  conv_lhs =>
    enter [2,s]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← translate f (a i) (a j), sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem rank_bound (f : G → ℝ) (a : I → G) :
    (Fintype.card I : ℝ)^2 * (∑ k, corr f k ^ 2) ≤
      (Fintype.card G : ℝ) * ∑ i, ∑ j, corr f (a i - a j) ^ 2 := by
  rw [← gram f a]
  have e : (∑ s, ∑ t, kernel f a s t ^ 2) =
      ∑ k, ∑ s, kernel f a s (s+k) ^ 2 := by
    rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset G))
      (f := fun k s => kernel f a s (s+k) ^ 2)]
    refine sum_congr rfl fun s _ => ?_
    symm
    apply Fintype.sum_equiv (Equiv.addLeft s)
    intro k
    rfl
  rw [e, mul_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_pow, ← diagonal f a k]
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset G)
    (fun _ => (1:ℝ)) (fun s => kernel f a s (s+k))

#print axioms rank_bound
end BlueTranslationRank
