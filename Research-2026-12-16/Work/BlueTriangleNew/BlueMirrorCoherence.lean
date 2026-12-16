import Mathlib
open Finset
namespace BlueMirrorCoherence
noncomputable section

def triangle (m : ℕ) (f g : ℕ → ℂ) :=
  ∑ j ∈ range m, ∑ k ∈ range (m-j), f j * g k

def mode (z : ℂ) (j : ℕ) := z^j

lemma orthog (m : ℕ) (z w : ℂ) (hz : z^m=1) (hw : w^m=1)
    (hz1 : z ≠ 1) (hw1 : w ≠ 1) (hw0 : w ≠ 0) :
    triangle m (mode z) (mode w) = if z=w then (m:ℂ)/(w-1) else 0 := by
  have key : triangle m (mode z) (mode w) * (w-1) =
      (∑ j ∈ range m, (z/w)^j) - ∑ j ∈ range m, z^j := by
    unfold triangle mode
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have he : w^(m-j) = 1 / w^j := by
      apply (eq_div_iff (pow_ne_zero j hw0)).mpr
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le, hw]
    rw [← mul_sum, mul_assoc, geom_sum_mul, he, div_pow]
    ring
  rw [geom_sum_eq hz1, hz, sub_self, zero_div, sub_zero] at key
  split
  next h =>
    subst z
    rw [div_self hw0] at key
    simpa using (eq_div_iff (sub_ne_zero.mpr hw1)).mpr (by simpa using key :
      triangle m (mode w) (mode w) * (w-1) = (m:ℂ))
  next h =>
    have hzw : z/w ≠ 1 := by simpa [div_eq_iff hw0] using h
    rw [geom_sum_eq hzw, div_pow, hz, hw, div_one, sub_self, zero_div] at key
    exact (mul_eq_zero.mp key).resolve_right (sub_ne_zero.mpr hw1)

variable {ι : Type*} [DecidableEq ι]

def waves (I : Finset ι) (z c : ι → ℂ) (j : ℕ) :=
  ∑ i ∈ I, c i * z i ^ j

theorem exactSquare (m : ℕ) (I : Finset ι) (z c : ι → ℂ)
    (hroot : ∀ i ∈ I, z i ^ m = 1)
    (hone : ∀ i ∈ I, z i ≠ 1)
    (hnz : ∀ i ∈ I, z i ≠ 0)
    (hinj : Set.InjOn z I) :
    triangle m (waves I z c) (waves I z c) =
      ∑ i ∈ I, c i ^ 2 * ((m:ℂ)/(z i-1)) := by
  have hsum : triangle m (waves I z c) (waves I z c) =
       ∑ i ∈ I, ∑ l ∈ I, c i*c l * triangle m (mode (z i)) (mode (z l)) := by
    unfold triangle waves mode
    simp only [sum_mul_sum]
    simp only [mul_sum]

    simp_rw [show ∀ j k : ℕ, ∀ i l : ι,
      c i * z i ^ j * (c l * z l ^ k) = c i * c l * (z i ^ j * z l ^ k) from
        fun _ _ _ _ => by ring]
    conv_lhs =>
      enter [2,j]
      rw [sum_comm]
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
  rw [hsum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · rw [orthog m _ _ (hroot i hi) (hroot i hi) (hone i hi) (hone i hi) (hnz i hi),
      ite_eq_left rfl, sq]
  · intro l hl hli
    have h : z i ≠ z l := fun e => hli (hinj hi hl e).symm
    rw [orthog m _ _ (hroot i hi) (hroot l hl) (hone i hi) (hone l hl) (hnz l hl),
      ite_eq_right h, mul_zero]
end
end BlueMirrorCoherence
#print axioms BlueMirrorCoherence.exactSquare

