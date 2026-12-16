import Mathlib
namespace BlueMixed

theorem reduce {R : Type*} [CommRing R] (B : R → R → R)
    (hl : ∀ x y z, B (x+y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y+z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x) (f i t : R) (hf : f = i+t) :
    B f f - B t t = 2*B f i - B i i := by
  subst f
  rw [hl, hr, hr, hl, sym t i]
  ring

theorem large (h z γ σ : ℝ) (hz : γ ≤ z)
    (hd : z ≤ 1/2-h-σ) (hu : h ≤ 1/20-σ) :
    min h (z/2) + (1-z) ≤ 1-γ/2 ∧
    min h (z/2) + 19/20 ≤ 1-σ ∧
    min h (z/2) + (1/2+z) ≤ 1-σ := by
  have x := min_le_left h (z/2)
  have y := min_le_right h (z/2)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem small (H V q : ℝ) (hv : 0 < V) (hq : 0 < q) (hh : 0 < H) :
    H / (V * Real.sqrt q) * (V*q/H) = Real.sqrt q := by
  have hs : 0 < Real.sqrt q := by positivity
  field_simp
  nlinarith [Real.sq_sqrt hq.le]
end BlueMixed
#print axioms BlueMixed.reduce
#print axioms BlueMixed.large
#print axioms BlueMixed.small
