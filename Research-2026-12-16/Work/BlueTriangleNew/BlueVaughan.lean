import Mathlib
namespace BlueVaughan

theorem margins (a b h θ c w : ℝ) (hc : 0 < c) (hw : 0 ≤ w)
    (hh : 0 ≤ h) (ha : a ≤ b) (hb : b ≤ 1/2+θ)
    (ht : 1 ≤ a+b-w+c) (hs : h+33*θ/20+10*c ≤ 1/40) :
    let d := a+b-1-w+c
    let t := a+b-2*w
    1/3 < a-w ∧
    h+17*d/20+c-3*t/20+(b-w)/4 < -c ∧
    h+d+c-(a-w)/8 < -c := by
  dsimp
  exact ⟨by linarith, by linarith, by linarith⟩

theorem split_packet {R : Type*} [CommRing R] (B : R → R → R)
    (hl : ∀ x y z, B (x+y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y+z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x) (f i t : R) (hf : f = i+t) :
    B f f - B i i = B t (2*f-t) := by
  subst f
  rw [show 2*(i+t)-t = i+(i+t) by ring, hl, hr i, hr t i (i+t), sym i t]
  ring

theorem selector (g i j k l : ℤ) (hg : g ≠ 0) (u v : ℤ)
    (bez : u*i+v*j=1) (eq : k*(g*j)=l*(g*i)) :
    ∃ n : ℤ, k=n*i ∧ l=n*j := by
  have rel : k*j=l*i := by
    apply mul_left_cancel₀ hg
    linear_combination eq
  refine ⟨u*k+v*l, ?_, ?_⟩
  · linear_combination -k*bez + v*rel
  · linear_combination -l*bez - u*rel
end BlueVaughan
#print axioms BlueVaughan.margins
#print axioms BlueVaughan.split_packet
#print axioms BlueVaughan.selector
