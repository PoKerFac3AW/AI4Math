import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace ThreeRows
open Finset

def Grid (A : Finset ℂ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, dist x y = n

def Row (A : Finset ℂ) : Prop :=
  Grid A ∧ A.card = 3 ∧ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
    ∀ u : ℂ, dist u x = 1 → dist u y = 1 → u ∈ A

lemma mid {a b u : ℂ} (ha : dist u a = 1) (hb : dist u b = 1)
    (hab : dist a b = 2) : 2*u = a+b := by
  have hpar : ∀ x y : ℂ, ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
    intro x y
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h := hpar (u-a) (u-b)
  rw [show u-a-(u-b)=b-a by ring, ←dist_eq_norm, ←dist_eq_norm, ←dist_eq_norm,
    ha,hb,dist_comm b a,hab] at h
  have h0 : u-a+(u-b)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u-a+(u-b))])
  linear_combination h0

theorem row_of_free (z d : ℂ) (hd : ‖d‖ = 1) (U : Finset ℕ) (hc : 3 ≤ U.card) :
    ∃ A : Finset ℂ, Row A ∧ A ⊆ U.image (fun i : ℕ => z+(i:ℂ)*d) := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*d
  have hdist : ∀ i j : ℕ, i ≤ j → dist (p i) (p j) = ((j-i:ℕ):ℝ) := by
    intro i j hij
    rw [dist_comm, dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
      rw [Nat.cast_sub hij]
      unfold p
      ring, norm_mul, Complex.norm_natCast, hd, mul_one]
  have hgrid : Grid (U.image p) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases le_total i j with h|h
    · exact ⟨j-i,hdist i j h⟩
    · exact ⟨i-j,(dist_comm _ _).trans (hdist j i h)⟩
  have hne : ∀ i j : ℕ, i < j → p i ≠ p j := by
    intro i j hij
    apply dist_pos.mp
    rw [hdist i j hij.le]
    exact_mod_cast (show 0 < j-i by omega)
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  let i := U.min' hU
  have hi : i ∈ U := Finset.min'_mem U hU
  have h2 : 1 < (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp h2
  have hsort : ∃ j k : ℕ, j ∈ U ∧ k ∈ U ∧ i < j ∧ j < k := by
    obtain ⟨hj',hjU⟩ := Finset.mem_erase.mp hj
    obtain ⟨hk',hkU⟩ := Finset.mem_erase.mp hk
    have hij : i ≤ j := Finset.min'_le U j hjU
    have hik : i ≤ k := Finset.min'_le U k hkU
    rcases lt_or_gt_of_ne hjk with h|h
    · exact ⟨j,k,hjU,hkU,by omega,h⟩
    · exact ⟨k,j,hkU,hjU,by omega,h⟩
  obtain ⟨m,n,hm,hn,him,hmn⟩ := hsort
  let A : Finset ℂ := {p i,p m,p n}
  have hsub : A ⊆ U.image p := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · exact Finset.mem_image.mpr ⟨m,hm,rfl⟩
    · exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
  have hin := him.trans hmn
  refine ⟨A, ⟨fun x hx y hy => hgrid x (hsub hx) y (hsub hy), ?_, p i, by simp [A], p n,
    by simp [A], hne i n hin, ?_⟩, hsub⟩
  · simp [A,hne i m him,hne i n hin,hne m n hmn]
  intro u hu hv
  have ht := dist_triangle (p i) u (p n)
  rw [hdist i n hin.le,dist_comm (p i) u,hu,hv] at ht
  have hle : n-i ≤ 2 := by exact_mod_cast (show ((n-i:ℕ):ℝ) ≤ 2 by linarith)
  have h2' : dist (p i) (p n) = 2 := by
    rw [hdist i n hin.le,show n-i = 2 by omega]
    norm_num
  have he := mid hu hv h2'
  have hu' : u = p m := by
    have hm' : m=i+1 := by omega
    have hn' : n=i+2 := by omega
    rw [hn'] at he
    rw [hm']
    unfold p at he ⊢
    push_cast at he ⊢
    linear_combination he / 2
  simp [hu', A]
#print axioms row_of_free
end ThreeRows