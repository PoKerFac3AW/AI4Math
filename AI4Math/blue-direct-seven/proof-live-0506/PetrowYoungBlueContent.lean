import PetrowYoungBlueQuartic
open Polynomial Finset
open scoped Classical
namespace PetrowYoungContent
noncomputable section
section Ring
variable {R:Type*} [CommRing R]
def G (c d:R): R[X] := (X-C c)*(X-C d)
def lin (a b:R):R[X] := C a*X+C b
def normalized (a b c d:R):R[X] :=
  C a*G c d - lin a b * (G c d).derivative

/-- Wronskian factoring by the common coefficient content, over every ring,
without dividing values at singular points or assuming invertibility. -/
theorem split {g a b c d:R} {F:R[X]} (he:F-G c d=C g*lin a b) :
    F.derivative*G c d-F*(G c d).derivative=C g*normalized a b c d := by
  have h:F=C g*lin a b+G c d := sub_eq_iff_eq_add.mp he
  rw [h];simp [normalized,lin,derivative_mul];ring

theorem deriv_normalized (a b c d:R): (normalized a b c d).derivative = -C 2*lin a b := by
  have h : C (2:R)=(2:R[X]) := by exact map_ofNat C 2
  rw [h];simp [normalized,lin,G,derivative_mul];ring
end Ring
section Field
variable {K:Type*} [Field K]
/-- After removing the greatest common p-adic power of the two coefficient
differences, the remaining critical polynomial is separable on every active
fiber (even for arbitrarily coincident shifts). -/
theorem nonsingular {a b c d x:K} (h2:(2:K)≠0) (hn:a≠0 ∨ b≠0)
    (hu:(G c d).eval x ≠0) (hW:(normalized a b c d).eval x=0) :
    (normalized a b c d).derivative.eval x≠0 := by
  intro hh
  rw [deriv_normalized] at hh
  simp only [eval_mul,eval_neg,eval_C,neg_mul,neg_eq_zero,mul_eq_zero] at hh
  have hl : (lin a b).eval x=0 := hh.resolve_left h2
  rw [normalized,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,hl,zero_mul,sub_zero] at hW
  have ha := (mul_eq_zero.mp hW).resolve_right hu
  have hb:b=0 := by simpa [lin,ha] using hl
  exact hn.elim (fun h=>h ha) (fun h=>h hb)
end Field
end
end PetrowYoungContent
#print axioms PetrowYoungContent.nonsingular