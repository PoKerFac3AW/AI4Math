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
namespace ThreeRows

open Finset
theorem blue188_gen_coords (z d : ℂ) (hd : ‖d‖ = 1) (s : ℂ) (i : ℕ)
    (ha : dist s (z + ((i:ℕ):ℂ)*d) = 1)
    (hb : dist s (z + ((i+1:ℕ):ℂ)*d) = 1) :
    ((s - z) / d).re = (i:ℝ)+1/2 ∧ ((s-z)/d).im ^ 2 = 3/4 := by
  have hd' : d ≠ 0 := by intro he; simp [he] at hd
  have H : ∀ j : ℕ, dist s (z+(j:ℂ)*d) = 1 →
      (((s-z)/d).re - (j:ℝ))^2 + ((s-z)/d).im^2 = 1 := by
    intro j hj
    have he : ‖(s-z)/d - (j:ℂ)‖ = 1 := by
      rw [show (s-z)/d - (j:ℂ) = (s - (z+(j:ℂ)*d))/d by field_simp; ring,
        norm_div, hd, div_one, ← dist_eq_norm, hj]
    have ht := Complex.normSq_eq_norm_sq ((s-z)/d - (j:ℂ))
    rw [he, Complex.normSq_apply] at ht
    simpa [pow_two] using ht
  have h0 := H _ ha
  have h1 := H _ hb
  push_cast at h0 h1
  have hre : ((s-z)/d).re = (i:ℝ)+1/2 := by nlinarith
  rw [hre] at h0
  exact ⟨hre, by nlinarith⟩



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
  rw [show u-a-(u-b)=b-a by ring, ←dist_eq_norm b a, ←dist_eq_norm u a, ←dist_eq_norm u b,
    ha,hb,dist_comm b a,hab] at h
  have h0 : u-a+(u-b)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u-a+(u-b))])
  linear_combination h0

lemma centers {x y a b : ℂ} {X : Finset ℂ} (hg : Grid X)
    (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby : dist b y=1) :
    a=b ∨ dist a b ^ 2 = 3 := by
  obtain ⟨n, h⟩ := hg x hx y hy
  have hp : 0 < (n:ℝ) := h ▸ dist_pos.mpr hn
  have hu := dist_triangle x a y
  rw [h,dist_comm x a,hax,hay] at hu
  have h1 : 0 < n := by exact_mod_cast hp
  have h2 : n ≤ 2 := by exact_mod_cast (show (n:ℝ) ≤ 2 by linarith)
  interval_cases n
  · norm_num at h
    let d := y-x
    have hd : ‖d‖=1 := by unfold d; rw [←dist_eq_norm,dist_comm,h]
    have H : ∀ u, dist u x = 1 → dist u y = 1 →
        ((u-x)/d).re = 1/2 ∧ ((u-x)/d).im ^2 = 3/4 := by
      intro u hux huy
      simpa using blue188_gen_coords x d hd u 0 (by simpa using hux)
        (by simpa [d] using huy)
    obtain ⟨ar,ai⟩ := H a hax hay
    obtain ⟨br,bi⟩ := H b hbx hby
    have hh : dist a b = ‖(a-x)/d-(b-x)/d‖ := by
      rw [←sub_div,sub_sub_sub_cancel_right,norm_div,hd,div_one,dist_eq_norm]
    have he : dist a b ^ 2 = (((a-x)/d).im-((b-x)/d).im)^2 := by
      rw [hh,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ar,br]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ai.trans bi.symm) with es | es
    · left
      rw [es,sub_self] at he
      exact dist_eq_zero.mp (by nlinarith)
    · right
      rw [he,es]
      nlinarith
  · norm_num at h
    left
    have eu := mid hax hay h
    have ev := mid hbx hby h
    linear_combination eu/2 - ev/2


lemma shared {X A : Finset ℂ} (gx : Grid X) (ga : Grid A)
    {x y a b : ℂ} (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby : dist b y=1) :
    a=b := by
  rcases centers gx hx hy hn hax hay hbx hby with e|e
  · exact e
  obtain ⟨n, h⟩ := ga a ha b hb
  rw [h] at e
  have hh : n^2 = 3 := by exact_mod_cast e
  exfalso
  by_cases g : n ≤ 1
  · nlinarith
  · have : 2 ≤ n := by omega
    nlinarith

end ThreeRows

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

noncomputable def line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
lemma distant {z d a r : ℂ} (hd : ‖d‖=1) (hr : r ∈ line z d) (ha : a ∉ line z d)
    (hra : dist r a=1) (hmid : ¬(dist (z+3*d) a=1 ∧ dist (z+4*d) a=1)) :
    ∃ b ∈ line z d, Clear (dist b a ^2) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  have mem (j : ℕ) (hj : j<8) : z+(j:ℂ)*d ∈ line z d :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  interval_cases i <;> norm_num at hra ⊢
  · refine pick_step _ d a _ hd hra ha (by convert mem 1 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 4 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 5 (by decide) using 1 <;> norm_num <;> ring),.inr (by convert mem 7 (by decide) using 1 <;> norm_num <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 2 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 5 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 6 (by decide) using 1 <;> norm_num <;> ring),.inl (by convert mem 0 (by decide) using 1 <;> norm_num <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 3 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 6 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 7 (by decide) using 1 <;> norm_num <;> ring),.inl (by convert mem 1 (by decide) using 1 <;> norm_num <;> ring)⟩
  · refine pick_step _ d a _ hd hra ha (by convert mem 4 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 7 (by decide) using 1 <;> norm_num <;> ring) ?_
    refine .inr ⟨(by convert mem 6 (by decide) using 1 <;> norm_num <;> ring),(by convert mem 0 (by decide) using 1 <;> norm_num <;> ring),(by convert mem 2 (by decide) using 1 <;> norm_num <;> ring),?_⟩
    intro h; apply hmid
    exact ⟨hra,by convert h using 2; ring⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 3 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 0 (by decide) using 1 <;> norm_num <;> ring) ?_
    refine .inr ⟨(by convert mem 1 (by decide) using 1 <;> norm_num <;> ring),(by convert mem 7 (by decide) using 1 <;> norm_num <;> ring),(by convert mem 5 (by decide) using 1 <;> norm_num <;> ring),?_⟩
    intro h; apply hmid
    exact ⟨by convert h using 2; ring,hra⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 4 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 1 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 0 (by decide) using 1 <;> norm_num <;> ring),.inl (by convert mem 6 (by decide) using 1 <;> norm_num <;> ring)⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 5 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 2 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 1 (by decide) using 1 <;> norm_num <;> ring),.inl (by convert mem 7 (by decide) using 1 <;> norm_num <;> ring)⟩
  · refine pick_step _ (-d) a _ (by simpa using hd) hra ha (by convert mem 6 (by decide) using 1 <;> norm_num <;> ring) (by convert mem 3 (by decide) using 1 <;> norm_num <;> ring) ?_
    exact .inl ⟨(by convert mem 2 (by decide) using 1 <;> norm_num <;> ring),.inr (by convert mem 0 (by decide) using 1 <;> norm_num <;> ring)⟩
#print axioms distant

open Finset
lemma gridLine (z d : ℂ) (hd : ‖d‖=1) :
    ThreeRows.Grid (line z d) ∧ (line z d).card = 8 := by
  let p (i : ℕ) := z+(i:ℂ)*d
  have hdist : ∀ i j : ℕ, i ≤ j → dist (p i) (p j) = ((j-i:ℕ):ℝ) := by
    intro i j hij
    rw [dist_comm, dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
      rw [Nat.cast_sub hij]
      unfold p
      ring, norm_mul, Complex.norm_natCast, hd, mul_one]
  constructor
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases le_total i j with h|h
    · exact ⟨j-i,hdist i j h⟩
    · exact ⟨i-j,(dist_comm _ _).trans (hdist j i h)⟩
  · have inj : Function.Injective p := by
      intro i j he
      have heq := dist_eq_zero.mpr he
      rcases le_total i j with h|h
      · rw [hdist i j h] at heq
        have : j-i=0 := by exact_mod_cast heq
        omega
      · rw [dist_comm,hdist j i h] at heq
        have : i-j=0 := by exact_mod_cast heq
        omega
    exact (card_image_of_injective _ inj).trans (card_range _)

theorem first {F : Finset (Finset ℂ)} {A : Finset ℂ} (ha : A∈F) (hs : F.card ≤ 7)
    (hline : ∀ B∈F, ∃ z d : ℂ, ‖d‖=1 ∧ B=line z d) :
    ∃ a∈A, ∀ B∈F, a∉B → ∀ r∈B, dist r a=1 → ∃ b∈B, Clear (dist b a ^2) := by
  classical
  choose! z d hd he using hline
  have hA : ThreeRows.Grid A ∧ A.card=8 := by
    have hh := gridLine (z A) (d A) (hd A ha)
    rw [← he A ha] at hh
    exact hh
  by_contra! hn
  choose! f hf hnot r hr hra hbad using hn
  have hit (a : ℂ) (h : a∈A) :
      dist a (z (f a)+3*d (f a))=1 ∧ dist a (z (f a)+4*d (f a))=1 := by
    rw [dist_comm a,dist_comm a]
    by_contra hmid
    obtain ⟨b,hb,hgood⟩ := distant (z:=z (f a)) (r:=r a) (a:=a) (hd _ (hf a h)) (by rw [←he _ (hf a h)]; exact hr a h)
      (by rw [←he _ (hf a h)]; exact hnot a h) (hra a h) hmid
    rw [←he _ (hf a h)] at hb
    exact hbad a h b hb hgood
  have inj : Set.InjOn f A := by
    intro a ha' b hb e
    have h1 := hit a ha'
    have h2 := hit b hb
    change f a = f b at e
    rw [←e] at h2
    let x := z (f a)
    let y := d (f a)
    have hd' : ‖y‖=1 := hd _ (hf a ha')
    have hn' : x+3*y≠x+4*y := by
      intro hxy
      have ey : y=0 := by linear_combination -hxy
      simp [ey] at hd'
    have hx : x+3*y ∈ line x y := mem_image.mpr ⟨3,by decide,by norm_num⟩
    have hy : x+4*y ∈ line x y := mem_image.mpr ⟨4,by decide,by norm_num⟩
    exact ThreeRows.shared (gridLine x y hd').1 hA.1 hx hy hn' ha' hb h1.1 h1.2 h2.1 h2.2
  have hle := card_le_card_of_injOn f hf inj
  omega
#print axioms first
end SevenAlt

