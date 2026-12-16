import Mathlib
open MeasureTheory
namespace BlueOneColumn
noncomputable section

def back (f : ℝ → ℝ) (d y : ℝ) := (f y - f (y-d))^2

/-- A two-block bound, including the single mixed case across X. -/
theorem lower_end (f U V : ℝ → ℝ) (X d y : ℝ) (hd : 0 ≤ d)
    (hu : ∀ z, 0 ≤ U z) (hv : ∀ z, 0 ≤ V z)
    (u : ∀ z, y-d ≤ z → z ≤ y → X ≤ z → back f d z ≤ U z)
    (v : ∀ z, y-2*d ≤ z → z ≤ y → z < X → back f (d/2) z ≤ V z) :
    back f (2*d) y ≤ 2*(U y+U (y-d)) +
      4*(V y+V (y-d/2)+V (y-d)+V (y-3*d/2)) := by
  have h2 (a b c : ℝ) : (a-c)^2 ≤ 2*((a-b)^2+(b-c)^2) := by
    nlinarith [sq_nonneg (a-2*b+c)]
  have e := h2 (f y) (f (y-d)) (f (y-2*d))
  have e1 := h2 (f y) (f (y-d/2)) (f (y-d))
  have e2 := h2 (f (y-d)) (f (y-3*d/2)) (f (y-2*d))
  unfold back at *
  by_cases a : X ≤ y-d
  · have b := u y (by linarith) le_rfl (by linarith)
    have c := u (y-d) le_rfl (by linarith) a
    rw [show y-d-d=y-2*d by ring] at c
    linarith [hv y, hv (y-d/2), hv (y-d), hv (y-3*d/2)]
  have b := v (y-d) (by linarith) (by linarith) (by linarith)
  have c := v (y-3*d/2) (by linarith) (by linarith) (by linarith)
  rw [show y-d-d/2=y-3*d/2 by ring] at b
  rw [show y-3*d/2-d/2=y-2*d by ring] at c
  by_cases a' : X ≤ y
  · linarith [u y (by linarith) le_rfl a', hu (y-d), hv y, hv (y-d/2)]
  have g := v y (by linarith) le_rfl (by linarith)
  have h := v (y-d/2) (by linarith) (by linarith) (by linarith)
  rw [show y-d/2-d/2=y-d by ring] at h
  linarith [hu y, hu (y-d)]

theorem upper_end (f U W : ℝ → ℝ) (X d y : ℝ)
    (hu : ∀ z, 0 ≤ U z) (hw : 0 ≤ W y)
    (u : y < 2*X → back f d y ≤ U y ∧ back f d (y-d) ≤ U (y-d))
    (w : 2*X ≤ y → back f (2*d) y ≤ W y) :
    back f (2*d) y ≤ 2*(U y+U (y-d))+W y := by
  rcases lt_or_ge y (2*X) with a|a
  · obtain ⟨b,c⟩ := u a
    unfold back at *
    rw [show y-d-d=y-2*d by ring] at c
    nlinarith [sq_nonneg (f y-2*f (y-d)+f (y-2*d))]
  · linarith [w a, hu y, hu (y-d)]

def center (f : ℝ → ℝ) (x h : ℝ) := f (x+h) + f (x-h) - 2*f x

theorem transport (f : ℝ → ℝ) (x h d : ℝ) :
    (center f x h - center f x (h-2*d))^2 ≤
      2*(back f (2*d) (x+h)+back f (2*d) (x-h+2*d)) := by
  unfold center back
  rw [show x+(h-2*d)=x+h-2*d by ring, show x-(h-2*d)=x-h+2*d by ring,
    show x-h+2*d-2*d=x-h by ring]
  nlinarith [sq_nonneg ((f (x+h)-f (x+h-2*d))+(f (x-h+2*d)-f (x-h)))]

theorem sweep (X x v : ℝ) (hx : 0 < x) (h : X ≤ x) (h' : x ≤ 2*X)
    (a : 3/2 ≤ v) (b : v ≤ 7/2) :
    -(1/2) ≤ v-2*X/x ∧ v-2*X/x ≤ 5/2 := by
  have hu : 2*X/x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
  have hl : 1 ≤ 2*X/x := (le_div_iff₀ hx).mpr (by linarith)
  constructor <;> linarith

theorem gap (a c : ℝ) (ha : 1 ≤ a)
    (h : (Real.sqrt (5*a)-Real.sqrt (13/4*a))^2 ≤ 32*c) :
    1/175 < c := by
  have e : (Real.sqrt (5*a)-Real.sqrt (13/4*a))^2 =
      (Real.sqrt 5-Real.sqrt (13/4))^2*a := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 13/4), ← sub_mul, mul_pow,
        Real.sq_sqrt (by linarith : 0 ≤ a)]
  have u : (2236:ℝ)/1000 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have v : Real.sqrt (13/4) ≤ (1803:ℝ)/1000 := by
    rw [Real.sqrt_le_iff]; norm_num
  rw [e] at h
  have m := mul_le_mul_of_nonneg_left ha (sq_nonneg (Real.sqrt 5-Real.sqrt (13/4)))
  nlinarith

#print axioms lower_end
#print axioms upper_end
#print axioms transport
#print axioms sweep
#print axioms gap
end
end BlueOneColumn

namespace BlueOneColumn
noncomputable section

theorem local_identity (f : ℝ → ℝ) (x h d : ℝ) :
    center f x h - center f x (h-d) =
    (f (x+h)-f (x+h-d)) - (f (x-h+d)-f (x-h)) := by
  unfold center
  rw [show x+(h-d)=x+h-d by ring, show x-(h-d)=x-h+d by ring]
  ring

theorem local_image (X T x h d : ℝ) (hd : 0 < d)
    (hX : X ≤ x) (hx : x ≤ 2*X) (he : X = d*T)
    (ht : 0 < T) (ha : 3*x ≤ 4*T*h) (hb : 4*T*h ≤ 7*x) :
    X-4*d ≤ x-h+d ∧ x+h ≤ 2*X+4*d ∧
    d/2 ≤ (x+h)-(x-h+d) ∧ (x+h)-(x-h+d) ≤ 6*d := by
  have h1 : 3*d ≤ 4*h := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  have h2 : 2*h ≤ 7*d := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem local_gap (a c : ℝ) (ha : 1 ≤ a)
    (h : (Real.sqrt (5*a/4)-Real.sqrt (13/16*a))^2 ≤ c/4) :
    1/6 < c := by
  have z := gap a (c/32) (by linarith) (by
    have h1 : Real.sqrt (5*a) = 2*Real.sqrt (5*a/4) := by
      nth_rw 1 [show 5*a = (2:ℝ)^2*(5*a/4) by ring]
      rw [Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : Real.sqrt (13/4*a) = 2*Real.sqrt (13/16*a) := by
      rw [show 13/4*a = (2:ℝ)^2*(13/16*a) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [h1,h2,← mul_sub, mul_pow]
    linarith)
  linarith

#print axioms local_identity
#print axioms local_image
#print axioms local_gap
end
end BlueOneColumn
