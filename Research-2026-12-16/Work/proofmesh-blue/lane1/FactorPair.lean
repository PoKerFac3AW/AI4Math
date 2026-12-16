import Mathlib

theorem blue411_factor_pair : ∀ (B h x y : ℕ), B*x*y = h*(x+1)*(y+1)+2 →
  let D := B-h
  0 < D ∧ ∃ f g : ℕ, 0 < f ∧ 0 < g ∧
    f*g = h*h + D*(h+2) ∧ f+h = D*x ∧ g+h = D*y := by
  intro B h x y he D
  have hb : h < B := by
    by_contra! hn
    have hu := Nat.mul_le_mul_right y (Nat.mul_le_mul_right x hn)
    nlinarith [Nat.zero_le (h*x), Nat.zero_le (h*y)]
  have ed : D+h = B := Nat.sub_add_cancel hb.le
  have hc : D*x*y = h*x + h*y + h + 2 := by
    rw [← ed] at he
    linarith only [he]
  have hx : h < D*x := by
    by_contra! hn
    linarith [Nat.mul_le_mul_right y hn, Nat.zero_le (h*x)]
  have hy : h < D*y := by
    by_contra! hn
    linarith [Nat.mul_le_mul_right x hn, Nat.zero_le (h*y)]
  refine ⟨by omega,D*x-h,D*y-h, Nat.sub_pos_of_lt hx,Nat.sub_pos_of_lt hy,?_,
    Nat.sub_add_cancel hx.le,Nat.sub_add_cancel hy.le⟩
  have hf := Nat.sub_add_cancel hx.le
  have hg := Nat.sub_add_cancel hy.le
  have H := congrArg (fun t : ℕ => D*t) hc
  have H1 := congrArg (fun t : ℕ => t*(D*y-h)) hf
  have H2 := congrArg (fun t : ℕ => (D*x)*t) hg
  have H3 := congrArg (fun t : ℕ => h*t) hg
  linarith only [H,H1,H2,H3]
