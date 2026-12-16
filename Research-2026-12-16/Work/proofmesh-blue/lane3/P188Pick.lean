import Mathlib
namespace SevenAlt
abbrev P := ℕ × ℕ × ℕ
def pool : List P := [(2,14,45),(3,36,105),(3,45,96),(4,60,117),(4,76,189),(2,44,45),(5,110,153),(10,105,1377),(5,140,297),(10,135,2673),(5,155,288),(5,75,648),(2,62,21),(6,234,429),(3,126,105),(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,15,81),(2,41,225),(1,39,0),(1,60,0),(1,63,0),(1,28,0),(1,49,0),(1,44,0),(1,51,0),(1,19,0),(1,40,0),(1,12,0),(1,33,0),(7,294,225),(1,9,0),(1,16,0),(1,25,0),(1,36,0)]
def bad (d : ℝ) : Prop := ∃ x ∈ pool, (d*(x.1:ℝ) - x.2.1)^2 = x.2.2
def res (a b c d e f : ℤ) : ℤ :=
  (d^2*c-a^2*f-(d*b-a*e)^2)^2 - 4*a^2*f*(d*b-a*e)^2
def pair (k : ℤ) (x y : P) : ℤ :=
  res (4*x.1) (17*x.1 - (x.2.1:ℤ)) x.2.2 (k*y.1) ((k^2+1)*y.1-y.2.1) y.2.2
def poss (k : ℤ) : List P :=
  if k = 5 then [(2,65,81),(1,9,0),(1,25,0)]
  else if k = 3 then [(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,41,225),(1,25,0)]
  else [(1,10,9),(2,41,225),(1,9,0)]
theorem table : ([5,3,-3].all fun k : ℤ => pool.all fun x =>
    pool.all fun y => decide (pair k x y ≠ 0 ∨ x ∈ poss k)) = true := by
  decide +kernel

lemma collision (a b c d e f t : ℝ) (hx : (a*t+b)^2=c) (hy : (d*t+e)^2=f) :
    (d^2*c-a^2*f-(d*b-a*e)^2)^2 - 4*a^2*f*(d*b-a*e)^2 = 0 := by
  rw [←hx, ←hy]
  ring

lemma restrict (k : ℤ) (hk : k ∈ ([5,3,-3] : List ℤ)) (t : ℝ)
    (h4 : bad (17+4*t)) (h : bad (((k:ℝ)^2+1)+(k:ℝ)*t)) :
    ∃ x ∈ poss k, ((17+4*t)*(x.1:ℝ)-x.2.1)^2=x.2.2 := by
  obtain ⟨x,hx,ex⟩ := h4
  obtain ⟨y,hy,ey⟩ := h
  have hres : pair k x y = 0 := by
    unfold pair res
    have he := collision (4*x.1) (17*(x.1:ℝ) - x.2.1) x.2.2 ((k:ℝ)*y.1)
        (((k:ℝ)^2+1)*y.1-y.2.1) y.2.2 t (by convert ex using 2; ring) (by convert ey using 2; ring)
    exact_mod_cast he
  have hu := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table k hk) x hx) y hy
  exact ⟨x,(of_decide_eq_true hu).resolve_left (not_not.mpr hres),ex⟩

theorem pick (t : ℝ) (lo : -2<t) (hi : t≤2) :
    ¬ bad (17+4*t) ∨ (¬ bad (26+5*t) ∨ t=2) ∧
      ((0≤t ∧ ¬ bad (10+3*t)) ∨ (t≤0 ∧ ¬ bad (10-3*t)) ∨ t = -1 ∨ t=2) := by
  by_cases h : bad (17+4*t)
  · right
    constructor
    · by_contra! h0
      have H := restrict 5 (by simp) t h (by norm_num; exact h0.1)
      obtain ⟨x,hx,ex⟩ := H
      simp [poss] at hx
      rcases hx with rfl|rfl|rfl <;> norm_num at ex <;> nlinarith [lt_of_le_of_ne hi h0.2]
    · by_cases ht : 0≤t
      · by_cases hb : bad (10+3*t)
        · right; right; right
          obtain ⟨x,hx,ex⟩ := restrict 3 (by simp) t h (by norm_num; exact hb)
          simp [poss] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at ex <;> nlinarith
        · exact .inl ⟨ht,hb⟩
      · by_cases hb : bad (10-3*t)
        · right; right; left
          obtain ⟨x,hx,ex⟩ := restrict (-3) (by simp) t h (by norm_num; rw [sub_eq_add_neg] at hb; simpa using hb)
          simp [poss] at hx
          rcases hx with rfl|rfl|rfl <;> norm_num at ex <;> nlinarith
        · exact .inr (.inl ⟨le_of_not_ge ht,hb⟩)
  · exact .inl h
end SevenAlt

