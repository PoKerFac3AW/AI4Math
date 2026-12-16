import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto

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

def Clear (d : ℝ) := 15/2 < d ∧ d ≤ 64 ∧ ¬ bad d
lemma maxClear : Clear 64 := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  rintro ⟨x,hx,hex⟩
  have hc : pool.all (fun x => decide (((64:ℤ)*x.1 - x.2.1)^2 ≠ x.2.2)) = true := by decide +kernel
  have ht := of_decide_eq_true (List.all_eq_true.mp hc x hx)
  apply ht
  exact_mod_cast hex
lemma shifted (r e a : ℂ) (hd : ‖e‖=1) (hr : dist r a = 1) (k : ℝ) :
    dist (r+(k:ℂ)*e) a ^2 = 1+k^2+k*(dist (r+e) a ^2 - 2) := by
  have hu : ‖e‖^2=1 := by rw [hd]; norm_num
  have hv : ‖r-a‖^2=1 := by rw [←dist_eq_norm,hr]; norm_num
  rw [dist_eq_norm,dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hu hv ⊢
  linear_combination (k^2-k)*hu + (1-k)*hv
lemma pick_step (r e a : ℂ) (B : Finset ℂ) (he : ‖e‖=1) (hr : dist r a=1)
    (ha : a∉B) (h1 : r+e∈B) (h4 : r+4*e∈B)
    (halt : (r+5*e∈B ∧ (r-e∈B ∨ r+7*e∈B)) ∨
      (r+3*e∈B ∧ r-3*e∈B ∧ r-e∈B ∧ dist (r+e) a ≠ 1)) :
    ∃ b∈B, Clear (dist b a ^2) := by
  let t := dist (r+e) a ^ 2 - 2
  have lo : -2<t := by
    have hd : 0 < dist (r+e) a := dist_pos.mpr (by intro h; exact ha (h ▸ h1))
    unfold t; nlinarith
  have hi : t ≤ 2 := by
    have hu := dist_triangle (r+e) r a
    rw [dist_eq_norm (r+e) r,add_sub_cancel_left,he,hr] at hu
    unfold t; nlinarith [dist_nonneg (x:=r+e) (y:=a)]
  have H := shifted r e a he hr
  change ∀ k : ℝ, _ = 1+k^2+k*t at H
  have ern : r-e∈B → t≠2 := by
    intro h ht
    have h0 := H (-1)
    norm_num [ht,sub_eq_add_neg] at h0
    have h2 : r-e=a := dist_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
    exact ha (h2 ▸ h)
  rcases pick t lo hi with h | ⟨h5,h3⟩
  · refine ⟨_,h4,?_⟩
    have e4 := H 4
    norm_num at e4
    rw [e4]
    exact ⟨by linarith,by linarith,h⟩
  rcases halt with ⟨u,v⟩|⟨u,v,w,q⟩
  · rcases h5 with hn|ht
    · refine ⟨_,u,?_⟩
      have e5 := H 5
      norm_num at e5
      rw [e5]
      exact ⟨by linarith,by linarith,hn⟩
    · refine ⟨_,v.resolve_left (fun hr' => ern hr' ht),?_⟩
      have e7 := H 7
      norm_num [ht] at e7
      rw [e7]
      exact maxClear
  · rcases h3 with ⟨ht,hn⟩|⟨ht,hn⟩|ht|ht
    · refine ⟨_,u,?_⟩
      have e3 := H 3
      norm_num at e3
      rw [e3]
      exact ⟨by linarith,by linarith,hn⟩
    · refine ⟨_,v,?_⟩
      have e3 := H (-3)
      norm_num [sub_eq_add_neg] at e3
      rw [sub_eq_add_neg,e3]
      refine ⟨by linarith,by linarith,?_⟩
      convert hn using 1
    · exfalso; apply q; unfold t at ht; nlinarith [dist_nonneg (x:=r+e) (y:=a)]
    · exact absurd ht (ern w)
#print axioms pick_step

def line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
lemma distant {z d a r : ℂ} (hd : ‖d‖=1) (hr : r ∈ line z d) (ha : a ∉ line z d)
    (hra : dist r a=1) (hmid : ¬(dist (z+3*d) a=1 ∧ dist (z+4*d) a=1)) :
    ∃ b ∈ line z d, Clear (dist b a ^2) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  have mem (j : ℕ) (hj : j<8) : z+(j:ℂ)*d ∈ line z d :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  interval_cases i <;> norm_num at hra ⊢
  · refine pick_step _ d a _ hd hra ha (by convert mem 1 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 4 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 5 (by decide) using 1 <;> push_cast <;> ring),.inr (by convert mem 7 (by decide) using 1 <;> push_cast <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 2 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 5 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 6 (by decide) using 1 <;> push_cast <;> ring),.inl (by convert mem 0 (by decide) using 1 <;> push_cast <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 3 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 6 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 7 (by decide) using 1 <;> push_cast <;> ring),.inl (by convert mem 1 (by decide) using 1 <;> push_cast <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 4 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 7 (by decide) using 1 <;> push_cast <;> ring) ?_
    refine .inr ⟨(by convert mem 6 (by decide) using 1 <;> push_cast <;> ring),(by convert mem 0 (by decide) using 1 <;> push_cast <;> ring),(by convert mem 2 (by decide) using 1 <;> push_cast <;> ring),?_⟩
    intro h; apply hmid
    exact ⟨hra,by convert h using 2; ring⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 3 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 0 (by decide) using 1 <;> push_cast <;> ring) ?_
    refine .inr ⟨(by convert mem 1 (by decide) using 1 <;> push_cast <;> ring),(by convert mem 7 (by decide) using 1 <;> push_cast <;> ring),(by convert mem 5 (by decide) using 1 <;> push_cast <;> ring),?_⟩
    intro h; apply hmid
    exact ⟨by convert h using 2; ring,hra⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 4 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 1 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 0 (by decide) using 1 <;> push_cast <;> ring),.inl (by convert mem 6 (by decide) using 1 <;> push_cast <;> ring)⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 5 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 2 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 1 (by decide) using 1 <;> push_cast <;> ring),.inl (by convert mem 7 (by decide) using 1 <;> push_cast <;> ring)⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 6 (by decide) using 1 <;> push_cast <;> ring) (by convert mem 3 (by decide) using 1 <;> push_cast <;> ring) ?_
    exact .inl ⟨(by convert mem 2 (by decide) using 1 <;> push_cast <;> ring),.inr (by convert mem 0 (by decide) using 1 <;> push_cast <;> ring)⟩
#print axioms distant
end SevenAlt

