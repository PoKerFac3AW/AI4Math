import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
noncomputable section
open scoped Classical ComplexConjugate
namespace LatticeEight
open Finset
noncomputable def eta : ℂ := (1+(Real.sqrt 3:ℂ)*Complex.I)/2
def InGrid (z d x : ℂ) : Prop := ∃ m n : ℤ, x = z+((m:ℂ)+(n:ℂ)*eta)*d
def lat (m n : ℤ) := (m:ℂ)+(n:ℂ)*eta
def len (m n : ℤ) := m*m+m*n+n*n
lemma etaSq : eta^2 = eta-1 := by
  have h : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold eta
  linear_combination Complex.I^2 / 4 * h + 3/4 * Complex.I_sq
lemma etaBar : conj eta = 1-eta := by
  unfold eta
  simp only [map_div₀,map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring
lemma latNorm (m n : ℤ) : ‖lat m n‖^2=(len m n:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ←Complex.conj_mul']
  unfold lat len
  simp only [map_add,map_mul,map_intCast,etaBar]
  push_cast
  linear_combination -(n:ℂ)^2 * etaSq
lemma latEq {m n r s : ℤ} (h : lat m n = lat r s) : m=r ∧ n=s := by
  have he : lat (m-r) (n-s) = 0 := by unfold lat at *;push_cast;linear_combination h
  have hh := latNorm (m-r) (n-s)
  rw [he,norm_zero,zero_pow (by decide : 2≠0)] at hh
  have h0 : len (m-r) (n-s) = 0 := by exact_mod_cast hh.symm
  unfold len at h0
  have aux : (m-r)^2+(n-s)^2+(m-r+n-s)^2 = 0 := by linear_combination 2*h0
  have h1 : (m-r)^2=0 := by nlinarith [sq_nonneg (m-r),sq_nonneg (n-s),sq_nonneg (m-r+n-s)]
  have h2 : (n-s)^2=0 := by nlinarith [sq_nonneg (m-r),sq_nonneg (n-s),sq_nonneg (m-r+n-s)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
lemma latDist {z d x y : ℂ} (hd : ‖d‖=1) {m n r s : ℤ}
    (hx : x=z+lat m n*d) (hy : y=z+lat r s*d) : dist y x ^ 2 = (len (r-m) (s-n):ℝ) := by
  rw [dist_eq_norm,show y-x = lat (r-m) (s-n)*d by rw [hy,hx];unfold lat;push_cast;ring,
    norm_mul,hd,mul_one,latNorm]

lemma quad {a x y : ℂ} (hx : dist a x=1) (hy : dist a y=1) :
    (y-x)^2 + (dist y x : ℂ)^2 * (a-x)^2 = (dist y x : ℂ)^2 * (y-x) * (a-x) := by
  have ux : conj (a-x)*(a-x)=1 := by rw [Complex.conj_mul',←dist_eq_norm,hx];norm_num
  have uy : conj (a-y)*(a-y)=1 := by rw [Complex.conj_mul',←dist_eq_norm,hy];norm_num
  rw [dist_eq_norm, ←Complex.conj_mul']
  simp only [map_sub] at ux uy ⊢
  linear_combination (y-x)^2*ux + (y-x)*(a-x)*(uy-ux)

end LatticeEight
end
