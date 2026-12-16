import BlueCenteredPhysical
import Mathlib.Tactic
open Finset BlueCenteredPhysical
namespace BlueExactWindow
noncomputable section

def err (x : ℝ) := Chebyshev.psi x - x

lemma winprefix (N i h : ℕ) (hi : i ≤ N) :
    win z0 N h i = ∑ a ∈ Ioc (i-h) i, z0 a := by
  unfold win
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc, mem_Ioc]
  omega

lemma winprefix_psi (i : ℕ) :
    (∑ a ∈ Ioc 0 i, z0 a) = Chebyshev.psi i - i := by
  unfold z0 Chebyshev.psi
  rw [Nat.floor_natCast,sum_sub_distrib]
  simp

lemma window_psi (N i h : ℕ) (hi : i ≤ N) :
    win z0 N h i = err i - err ((i-h:ℕ):ℝ) := by
  rw [winprefix N i h hi, err, err, ← winprefix_psi, ← winprefix_psi]
  have he : Ioc 0 i = Ioc 0 (i-h) ∪ Ioc (i-h) i := by
    ext a
    simp only [mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 (i-h)) (Ioc (i-h) i) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioc.mp hb).1
  rw [he,sum_union hd]
  ring

lemma unit_cell (i : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    err (i+u) = err i - u := by
  have hf : ⌊(i:ℝ)+u⌋₊ = i := Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith,by linarith⟩
  unfold err Chebyshev.psi
  rw [hf,Nat.floor_natCast]
  ring

lemma exact_window (N i h : ℕ) (hi : i ≤ N) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    win z0 N h i =
     if h ≤ i then err (i+u) - err ((i:ℝ)+u-h) else err (i+u) + u := by
  rw [window_psi N i h hi,unit_cell i u hu hu']
  split
  · rename_i hhi
    rw [show (i:ℝ)+u-h = ((i-h:ℕ):ℝ)+u by rw [Nat.cast_sub hhi]; ring,
      unit_cell _ u hu hu']
    ring
  · rename_i hhi
    rw [Nat.sub_eq_zero_of_le (by omega : i ≤ h)]
    simp [err,Chebyshev.psi]

end
end BlueExactWindow
#print axioms BlueExactWindow.exact_window
