import Mathlib

namespace BlueSpectralTranslate

/-- A simultaneous lift of the progression and Kloosterman phase.
Here r0 = l*k, r = r0*b, the level is q = r*s.  The translation
correction from changing variables in the thin Fourier integral is
included.  The resulting level numerator is independent of w and v. -/
theorem lift (l k b s w z j n G v u : ℤ)
    (hl : l ≠ 0) (hk : k ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (hc : IsCoprime s b) (hi : s*w ∣ 1-(l*k*b*v)*u) :
    ∃ a t x : ℤ, b ∣ 1-s*a ∧ t = l*k*s*z*a-j*k ∧
      b ∣ x-z*w ∧ s*w ∣ x-b*v ∧ s*w ∣ 1-(l*k*x)*u ∧
      (G:ℚ)*u/(s*w) + (n:ℚ)*x/(b*s*w) - (n:ℚ)*j/(l*b*s) =
      ((G:ℚ)*u + (n:ℚ)*v)/(s*w) + (n:ℚ)*t/(l*k*b*s) := by
  obtain ⟨a,c,h⟩ := hc
  obtain ⟨d,hd⟩ := hi
  refine ⟨a,l*k*s*z*a-j*k,b*v+z*a*s*w,⟨c,?_⟩,rfl,⟨v-z*w*c,?_⟩,
    ⟨z*a,?_⟩,⟨d-l*k*z*a*u,?_⟩,?_⟩
  · linear_combination -h
  · linear_combination z*w*h
  · ring
  · linear_combination hd
  · have hl' : (l:ℚ) ≠ 0 := by exact_mod_cast hl
    have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    have hs' : (s:ℚ) ≠ 0 := by exact_mod_cast hs
    have hw' : (w:ℚ) ≠ 0 := by exact_mod_cast hw
    push_cast
    field_simp
    <;> ring

/-- Reversed spectral exponent test, including the excess product. -/
theorem reversed_margin (h t r : ℝ) :
    270*(h+r)+64*t < 25*((1+r+t)/2) ↔ 540*h+515*r+103*t<25 := by
  constructor <;> intro H <;> linarith

theorem union_margin (h t r δ : ℝ) (hd : 0 < δ)
    (hh : h ≤ 25/643-δ) (ht : t ≤ h+δ/2) (hr : r ≤ δ) :
    540*h+515*r+103*t < 25 := by
  linarith

#print axioms lift
#print axioms reversed_margin
#print axioms union_margin

end BlueSpectralTranslate
