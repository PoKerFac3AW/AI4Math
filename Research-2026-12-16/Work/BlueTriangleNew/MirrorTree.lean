import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace MirrorTree
open Real

-- A node holds its signed right-child increment.
inductive Tree where
  | leaf
  | fork (d : ℝ) (left right : Tree)

noncomputable def hit (b v : ℝ) : Tree → ℝ → ℝ → ℝ
  | .leaf, x, q => if b ≤ x ∧ q ≤ v then 1 else 0
  | .fork d l r, x, q =>
    if b ≤ x ∧ q ≤ v then 1 else
    (hit b v l (x-d) (q+d^2) + hit b v r (x+d) (q+d^2))/2

noncomputable def pot (a b v x q : ℝ) :=
  exp (a*(x-b) + a^2*(v-q)/2)

lemma step (a b v x q d : ℝ) :
    (pot a b v (x-d) (q+d^2) + pot a b v (x+d) (q+d^2))/2 ≤ pot a b v x q := by
  let z := a*(x-b) + a^2*(v-q)/2 - (a*d)^2/2
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (a*d)) (exp_pos z).le
  rw [cosh_eq, ← exp_add] at h
  calc
    _ = exp z * ((exp (a*d) + exp (-(a*d)))/2) := by
      rw [mul_div_assoc', mul_add, ← exp_add, ← exp_add]
      unfold pot
      dsimp [z]
      congr 1
      rw [add_comm]
      congr 2 <;> ring
    _ ≤ _ := by
      apply h.trans
      unfold pot
      apply le_of_eq
      congr 1
      dsimp [z]
      ring

theorem crossing (t : Tree) (a b v : ℝ) (ha : 0 ≤ a) (x q : ℝ) :
    hit b v t x q ≤ pot a b v x q := by
  have win : ∀ y w : ℝ, b ≤ y ∧ w ≤ v → 1 ≤ pot a b v y w := by
    intro y w hw
    unfold pot
    apply Real.one_le_exp_iff.mpr
    exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr hw.1))
      (div_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hw.2)) (by norm_num))
  induction t generalizing x q with
  | leaf =>
    rw [hit]
    split
    · exact win x q (by assumption)
    · exact (exp_pos _).le
  | fork d l r il ir =>
    rw [hit]
    split
    · exact win x q (by assumption)
    · apply le_trans _ (step a b v x q d)
      exact div_le_div_of_nonneg_right (add_le_add (il _ _) (ir _ _)) (by norm_num)

theorem tail (t : Tree) (b v : ℝ) (hb : 0 ≤ b) (hv : 0 < v) :
    hit b v t 0 0 ≤ exp (-(b^2)/(2*v)) := by
  apply le_trans (crossing t (b/v) b v (div_nonneg hb hv.le) 0 0)
  unfold pot
  apply le_of_eq
  congr 1
  field_simp
  ring
#print hit
#check tail
#print axioms tail
end MirrorTree


