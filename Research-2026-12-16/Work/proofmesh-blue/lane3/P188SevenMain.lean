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



namespace BlueEleven
def triples : List (ℕ × ℕ × ℕ) := [(2,14,45),(3,36,105),(3,45,96),(4,60,117),(4,76,189),(2,44,45),(5,110,153),(10,105,1377),(5,140,297),(10,135,2673),(5,155,288),(5,75,648),(2,62,21),(6,234,429),(3,126,105),(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,15,81),(2,41,225),(1,39,0),(1,60,0),(1,63,0),(1,28,0),(1,49,0),(1,44,0),(1,51,0),(1,19,0),(1,40,0),(1,12,0),(1,33,0),(7,294,225)]
end BlueEleven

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

theorem blue188_gen_dist (z d a b : ℂ) (hd : ‖d‖ = 1) (i j : ℕ) (hi : i < 7) (hj : j < 7)
    (hne : i+2 ≤ j ∨ j+2 ≤ i)
    (ha : dist a (z + ((i:ℕ):ℂ)*d) = 1)
    (ha' : dist a (z + ((i+1:ℕ):ℂ)*d) = 1)
    (hb : dist b (z + ((j:ℕ):ℂ)*d) = 1)
    (hb' : dist b (z + ((j+1:ℕ):ℂ)*d) = 1) :
    dist a b ^ 2 ∈ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  obtain ⟨har, hai⟩ := blue188_gen_coords z d hd a i ha ha'
  obtain ⟨hbr, hbi⟩ := blue188_gen_coords z d hd b j hb hb'
  have hdif : dist a b = ‖(a-z)/d - (b-z)/d‖ := by
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
  rw [hdif, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, har, hbr]
  have hh : (((a-z)/d).im - ((b-z)/d).im)^2 = 0 ∨
      (((a-z)/d).im - ((b-z)/d).im)^2 = 3 := by
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hai.trans hbi.symm)
    rcases he with h | h
    · left; rw [h]; ring
    · right; rw [h]; nlinarith
  have hk : ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 4 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 9 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 16 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 25 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 36 := by
    have he : (i:ℤ)-j = -6 ∨ (i:ℤ)-j = -5 ∨ (i:ℤ)-j = -4 ∨
        (i:ℤ)-j = -3 ∨ (i:ℤ)-j = -2 ∨ (i:ℤ)-j = 2 ∨ (i:ℤ)-j = 3 ∨
        (i:ℤ)-j = 4 ∨ (i:ℤ)-j = 5 ∨ (i:ℤ)-j = 6 := by omega
    rw [show (i:ℝ)+1/2-((j:ℝ)+1/2) = (((i:ℤ)-j : ℤ) : ℝ) by push_cast; ring]
    rcases he with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  simp only [← sq, Finset.mem_insert, Finset.mem_singleton]
  rcases hk with h|h|h|h|h <;> rcases hh with t|t <;> rw [h,t] <;> norm_num



theorem blue188_bound10 (z d a b c : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    4 ≤ ((Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ),
      dist s (z+(i:ℂ)*d) ≠ 1)).card := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  let S : Finset ℂ := {a,b,c}
  let B (s : ℂ) := (Finset.range 8).filter (fun i => dist s (p i) = 1)
  have far : ∀ s ∈ S, ∀ i j : ℕ, i+2 ≤ j → j < 8 →
       dist s (p i) = 1 → dist s (p j) = 1 → False := by
    intro s hs i j hij hj hi hj'
    have hdist : dist (p j) (p i) = ((j-i:ℕ):ℝ) := by
      rw [dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
        rw [Nat.cast_sub (by omega : i ≤ j)]
        unfold p
        ring, norm_mul, Complex.norm_natCast, hd, mul_one]
    have htri := dist_triangle (p j) (s) (p i)
    rw [hdist, dist_comm (p j), hj', hi] at htri
    have hle : j-i ≤ 2 := by exact_mod_cast (show ((j-i:ℕ):ℝ) ≤ 2 by linarith)
    have heq : j = i+2 := by omega
    have hab : ‖(p j - s) - (p i - s)‖ = 2 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hdist, show j-i = 2 by omega]
      norm_num
    have hpj : ‖p j - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hj']
    have hpi : ‖p i - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hi]
    have hpar : ∀ a c : ℂ, ‖a+c‖^2 + ‖a-c‖^2 = 2*‖a‖^2 + 2*‖c‖^2 := by
      intro a c
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have H := hpar (p j - s) (p i - s)
    rw [hab, hpj, hpi] at H
    have hzero : (p j - s) + (p i - s) = 0 := by
      apply norm_eq_zero.mp
      nlinarith
    rw [heq] at hzero
    have hmid : z + ((i+1:ℕ):ℂ)*d = s := by
      unfold p at hzero
      push_cast at hzero ⊢
      linear_combination (norm := ring) hzero / 2
    exact hdis (i+1) (by omega) (hmid.symm ▸ hs)

  have pair : ∀ s ∈ S, 2 ≤ (B s).card →
      ∃ i : ℕ, i < 7 ∧ B s = {i,i+1} ∧ dist s (p i) = 1 ∧ dist s (p (i+1)) = 1 := by
    intro s hs h
    obtain ⟨i,hii,j,hjj,hij⟩ := Finset.one_lt_card.mp h
    wlog hlt : i < j generalizing i j
    · exact this j hjj i hii hij.symm (by omega)
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hii
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hjj
    rw [Finset.mem_range] at hi hj
    have hh : j = i+1 := by
      by_contra hne
      exact far s hs i j (by omega) hj hei hej
    subst j
    refine ⟨i,by omega,?_,hei,hej⟩
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      obtain ⟨hk',hek⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk'
      by_cases hki : k < i
      · exact (far s hs k (i+1) (by omega) hj hek hej).elim
      by_cases hik : i+1 < k
      · exact (far s hs i k (by omega) hk' hei hek).elim
      omega
    · rintro (rfl|rfl)
      · exact hii
      · exact hjj
  have small : ∀ s ∈ S, (B s).card ≤ 2 := by
    intro s hs
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,_,he,_⟩ := pair s hs h
      rw [he]
      simp
    · omega
  have pair_small : ∀ x ∈ S, ∀ y ∈ S, dist x y ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) →
      (B x ∪ B y).card ≤ 3 := by
    intro x hx y hy hxy
    have hx' := small x hx
    have hy' := small y hy
    have hle := Finset.card_union_le (B x) (B y)
    by_contra hn
    obtain ⟨i,hi,ei,hxi,hxi'⟩ := pair x hx (by omega)
    obtain ⟨j,hj,ej,hyj,hyj'⟩ := pair y hy (by omega)
    have hnear : ¬ (i+2 ≤ j ∨ j+2 ≤ i) :=
      fun hs => hxy (blue188_gen_dist z d x y hd i j hi hj hs hxi hxi' hyj hyj')
    have hmeet : (B x ∩ B y).Nonempty := by
      rw [ei,ej]
      refine ⟨max i j, ?_⟩
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      omega
    have ht := Finset.card_union_add_card_inter (B x) (B y)
    have hm := Finset.card_pos.mpr hmeet
    omega
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have hu : (B a ∪ B b ∪ B c).card ≤ 4 := by
    have hab := pair_small a ha b hb dab
    have hac := pair_small a ha c hc dac
    have hbc := pair_small b hb c hc dbc
    have hlow := Finset.card_union_le (B a) (B b ∪ B c)
    rw [← Finset.union_assoc] at hlow
    have he := Finset.card_union_add_card_inter (B a ∪ B b) (B a ∪ B c)
    have hf : (B a ∪ B b) ∪ (B a ∪ B c) = B a ∪ B b ∪ B c := by
      ext k
      simp only [Finset.mem_union]
      tauto
    rw [hf] at he
    have hsub : B a ⊆ (B a ∪ B b) ∩ (B a ∪ B c) := by
      intro k hk
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hk,Finset.mem_union_left _ hk⟩
    have hh := Finset.card_le_card hsub
    omega
  let T := (Finset.range 8).filter (fun i => ∀ s ∈ S, dist s (p i) ≠ 1)
  have hall : Finset.range 8 ⊆ B a ∪ B b ∪ B c ∪ T := by
    intro i hi
    by_cases h : ∀ s ∈ S, dist s (p i) ≠ 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨s,hs,he⟩ := h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    apply Finset.mem_union_left
    rcases hs with rfl|rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩)
  have hm := (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hm
  change 4 ≤ T.card
  omega
lemma avoid (x : ℝ) (hc : Clear x) : x ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  intro he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with h|h|h|h|h|h|h|h|h|h
  · linarith [hc.1]
  · linarith [hc.1]
  · exact hc.2.2 ⟨(1,9,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,12,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,16,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,19,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,25,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,28,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,36,0),by decide, by norm_num [h]⟩
  · exact hc.2.2 ⟨(1,39,0),by decide, by norm_num [h]⟩
theorem three (geom : ∀ (z d a b : ℂ), ‖d‖=1 → a ∉ line z d → b ∉ line z d →
       (∃ r∈line z d, dist r a=1 ∨ dist r b=1) → 15/2<dist b a^2 → dist b a^2 ≤ 64 →
       (¬ ∃ t∈BlueEleven.triples, (dist b a^2*t.1-t.2.1)^2=(t.2.2:ℝ)) →
       ∃ c∈line z d, dist b c^2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
        dist a c^2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T) →
 (∀ B ∈ F, ∃ z d : ℂ, ‖d‖ = 1 ∧ B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
 ∀ A ∈ F, ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
 (∀ E ∈ F.erase A, ∃ r ∈ E, r ∈ R) →
 F.card ≤ 7 → ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
   dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
   dist a c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
   dist b c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
   let S : Finset ℂ := {a,b,c}
   S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
   3 + (F.filter (fun B => Disjoint B S)).card ≤ F.card :=
by
  classical
  intro Q F ht hline A ha R hr hi hh hsize
  obtain ⟨a,hA,good⟩ := first ha hsize hline
  obtain ⟨T, h0, hT⟩ := ht R hr hi
  obtain ⟨_, _, _, _, D, hd, _, hd0, hdx⟩ := hT ∅ h0
  have he : D = A := by
    by_contra hn
    obtain ⟨r, hrd, hrR⟩ := hh D (Finset.mem_erase.mpr ⟨hn, hd⟩)
    obtain ⟨s, hs, _⟩ := hd0 r hrd hrR
    exact Finset.notMem_empty s hs
  subst D
  have has : ({a} : Finset ℂ) ∈ T := (hdx a hA (by simp)).2
  obtain ⟨_, _, _, _, B, hb, hba, hbr, hbxt⟩ := hT {a} has
  have hab : a ∉ B := fun h => Finset.disjoint_left.mp hba h (by simp)
  have heB : B ∈ F.erase A := Finset.mem_erase.mpr ⟨fun e => hab (e.symm ▸ hA), hb⟩
  obtain ⟨r, hrB, hrR⟩ := hh B heB
  have hrd : dist r a = 1 := by simpa using hbr r hrB hrR
  obtain ⟨b,hbB,hbd⟩ := good B hb hab r hrB hrd
  have hne : a ≠ b := fun e => hab (e.symm ▸ hbB)
  have hba : dist b a ≠ 1 := by intro h; linarith [hbd.1,congrArg (fun x : ℝ => x^2) h]
  have hdb : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
    rw [dist_comm]; exact avoid _ hbd
  have habT := (hbxt b hbB (by simpa using hba)).2
  obtain ⟨_,_,_,_,C,hc,hcs,hcr,hcxt⟩ := hT _ habT
  obtain ⟨u,e,he,ru⟩ := hline C hc
  have haC : a∉C := fun h => Finset.disjoint_left.mp hcs h (by simp)
  have hbC : b∉C := fun h => Finset.disjoint_left.mp hcs h (by simp)
  obtain ⟨s,hsC,hsR⟩ := hh C (Finset.mem_erase.mpr ⟨fun eq => haC (eq.symm ▸ hA),hc⟩)
  have hu : dist s a=1 ∨ dist s b=1 := by simpa [or_comm] using hcr s hsC hsR
  have nexc : ¬ ∃ t∈BlueEleven.triples, (dist b a^2*t.1-t.2.1)^2=(t.2.2:ℝ) := by
    rintro ⟨t,ht,hE⟩
    have hsub : BlueEleven.triples ⊆ pool := by decide +kernel
    exact hbd.2.2 ⟨t,hsub ht,hE⟩
  obtain ⟨c,hcl,hbc,hac⟩ := geom u e a b he (by unfold line; rwa [←ru]) (by unfold line; rwa [←ru])
    ⟨s,by unfold line; rwa [←ru],hu⟩ hbd.1 hbd.2.1 nexc
  have hcC : c ∈ C := by rw [ru]; exact hcl
  have hcnot := Finset.disjoint_left.mp hcs hcC
  have hac' : a ≠ c := by intro h; exact hcnot (by simp [h])
  have hbc' : b ≠ c := by intro h; exact hcnot (by simp [h])
  have hcok : ∀ s ∈ insert b ({a} : Finset ℂ), dist c s ≠ 1 := by
    intro s hs heq
    rw [dist_comm] at heq
    rcases Finset.mem_insert.mp hs with h | h
    · subst s; apply hbc; simp [heq]
    · obtain rfl := Finset.mem_singleton.mp h
      apply hac; simp [heq]
  have htr := (hcxt c hcC hcok).2
  rw [show insert c (insert b ({a} : Finset ℂ)) = ({a,b,c} : Finset ℂ) by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm]] at htr
  obtain ⟨hsq,hsr,hsi,hk,_⟩ := hT _ htr
  have hcard : ({a,b,c} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne,hac']), Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  rw [hcard] at hk
  exact ⟨a,b,c,hne,hac',hbc',hdb,fun h => hac (Finset.mem_insert_of_mem h),
    fun h => hbc (Finset.mem_insert_of_mem h),hsq,hsr,hsi,hk⟩



#print axioms three
def Four (X : Finset ℂ) :=
  X.card = 4 ∧ ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d
theorem available (a b c : ℂ) (B : Finset ℂ)
    (hline : ∃ z d : ℂ, ‖d‖=1 ∧ B=(Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hdis : Disjoint B ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    ∃ W : Finset ℂ, Four W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ ({a,b,c} : Finset ℂ), dist w s ≠ 1 := by
  classical
  obtain ⟨z,d,hd,rfl⟩ := hline
  have hn : ∀ i : ℕ, i < 8 → z+(i:ℂ)*d ∉ ({a,b,c} : Finset ℂ) := by
    intro i hi hmem
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hmem
  let U := (Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ), dist s (z+(i:ℂ)*d) ≠ 1)
  have hc : 4≤U.card := blue188_bound10 z d a b c hd hn dab dac dbc
  obtain ⟨V,hv,hcard⟩ := Finset.exists_subset_card_eq hc
  let p (i : ℕ) := z+(i:ℂ)*d
  have hinj : Function.Injective p := by
    have dn : d≠0 := by intro h; simp [h] at hd
    intro i j h
    have he : (i:ℂ)=(j:ℂ) := mul_right_cancel₀ dn (add_left_cancel h)
    exact_mod_cast he
  refine ⟨V.image p,⟨(card_image_of_injective _ hinj).trans hcard,z,d,hd,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp (mem_filter.mp (hv hi)).1,rfl⟩
  · intro w h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,(mem_filter.mp (hv hi)).1,rfl⟩
  · intro w h s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [dist_comm]
    exact (mem_filter.mp (hv hi)).2 s hs

theorem extend (four : ∀ {F : Finset (Finset ℂ)}, F.card ≤ 4 → (∀ X∈F, X.card=4) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R) {Q S : Finset ℂ} {F : Finset (Finset ℂ)}
    (hs : S ⊆ Q) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    (hf : ∀ B ∈ F, B ⊆ Q)
    (hk : (F.filter (fun B => Disjoint B S)).card ≤ 4)
    (hw : ∀ B ∈ F, Disjoint B S →
      ∃ W : Finset ℂ, Four W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) ∧ ∀ B ∈ F, ∃ r ∈ B, r ∈ R := by
  classical
  let U := F.filter (fun B => Disjoint B S)
  have hw' : ∀ B∈U, ∃ W : Finset ℂ, Four W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1 :=
    fun B hb => hw B (mem_filter.mp hb).1 (mem_filter.mp hb).2
  choose! f hx hsub hfree using hw'
  have hh : ∀ X∈U.image f, Four X := by
    intro X hX
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hX
    exact hx B hb
  obtain ⟨R,hr,hrind,hrhit⟩ := four (F:=U.image f) (card_image_le.trans hk) (fun X hm => (hh X hm).1)
    (fun X hm => (hh X hm).2)
  have hr' : ∀ x∈R, x∈Q ∧ ∀ s∈S, dist x s≠1 := by
    intro x hm
    obtain ⟨X,hX,hx'⟩ := mem_biUnion.mp (hr hm)
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hX
    exact ⟨hf B (mem_filter.mp hb).1 (hsub B hb hx'),hfree B hb x hx'⟩
  refine ⟨R ∪ S, union_subset (fun x hm => (hr' x hm).1) hs,?_,?_⟩
  · intro x hx' y hy
    rcases mem_union.mp hx' with h1|h1 <;> rcases mem_union.mp hy with h2|h2
    · exact hrind x h1 y h2
    · exact (hr' x h1).2 y h2
    · rw [dist_comm]; exact (hr' y h2).2 x h1
    · exact hi x h1 y h2
  · intro B hb
    by_cases he : Disjoint B S
    · have hb' : B∈U := mem_filter.mpr ⟨hb,he⟩
      obtain ⟨r,hm,hR⟩ := hrhit (f B) (mem_image_of_mem f hb')
      exact ⟨r,hsub B hb' hm,mem_union_left _ hR⟩
    · obtain ⟨r,hm,hS⟩ := not_disjoint_iff.mp he
      exact ⟨r,hm,mem_union_right _ hS⟩
#print axioms extend
theorem p188_ranked_blocker_tree : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ B ∈ F, B ⊆ Q) →
  (¬ ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
    ∀ A ∈ F, ∃ a ∈ A, a ∈ R) →
  ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T :=
by
  classical
  intro Q F hQ hn R hr hir
  let miss := fun S : Finset ℂ => F.filter (fun B => Disjoint B S)
  let T := Q.powerset.filter fun S => Disjoint S R ∧
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧ S.card + (miss S).card ≤ F.card
  refine ⟨T, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, by simp, ?_⟩
    simpa only [Finset.card_empty, zero_add] using
      (Finset.card_le_card (show miss ∅ ⊆ F from Finset.filter_subset _ _))
  intro S hS
  obtain ⟨hsq, hsr, hi, hk⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hsq
  refine ⟨hs, hsr, hi, hk, ?_⟩
  let U := R.filter fun r => ∀ s ∈ S, dist r s ≠ 1
  have hu : ∀ r ∈ U, r ∈ R ∧ ∀ s ∈ S, dist r s ≠ 1 := fun _ h => Finset.mem_filter.mp h
  have hex : ∃ B ∈ F, Disjoint B (S ∪ U) := by
    by_contra! h
    apply hn
    refine ⟨S ∪ U, Finset.union_subset hs (fun _ hx => hr (hu _ hx).1), ?_, ?_⟩
    · intro x hx y hy _
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hi x hx y hy
      · rw [dist_comm]; exact (hu y hy).2 x hx
      · exact (hu x hx).2 y hy
      · exact hir x (hu x hx).1 y (hu y hy).1
    · intro B hB
      exact Finset.not_disjoint_iff.mp (h B hB)
  obtain ⟨B, hB, hd⟩ := hex
  have hdS : Disjoint B S := Finset.disjoint_left.mpr fun _ hx hs' =>
    Finset.disjoint_left.mp hd hx (Finset.mem_union_left _ hs')
  have hblock : ∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1 := by
    intro r hrB hrR
    by_contra! hh
    exact Finset.disjoint_left.mp hd hrB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrR, hh⟩))
  refine ⟨B, hB, hdS, hblock, ?_⟩
  intro b hb hbS
  have hbr : b ∉ R := by
    intro h
    obtain ⟨s, hs', hbs⟩ := hblock b hb h
    exact hbS s hs' hbs
  have hbs := Finset.disjoint_left.mp hdS hb
  refine ⟨hbr, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hQ B hB hb) hs), ?_, ?_, ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hbr
      · exact Finset.disjoint_left.mp hsr h
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx0 | hxS
    · subst x
      rcases Finset.mem_insert.mp hy with hy0 | hyS
      · simp [hy0]
      · exact hbS y hyS
    · rcases Finset.mem_insert.mp hy with hy0 | hyS
      · rw [hy0, dist_comm]; exact hbS _ hxS
      · exact hi _ hxS _ hyS
  · have hlt : (miss (insert b S)).card < (miss S).card := by
      apply Finset.card_lt_card
      constructor
      · intro A ha
        obtain ⟨haf, had⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haf, Finset.disjoint_left.mpr fun x hxa hxs =>
          Finset.disjoint_left.mp had hxa (Finset.mem_insert_of_mem hxs)⟩
      · intro h
        have hbad := (Finset.mem_filter.mp (h (show B ∈ miss S from Finset.mem_filter.mpr ⟨hB, hdS⟩))).2
        exact Finset.disjoint_left.mp hbad hb (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hbs]
    omega


open Finset

theorem seven (geom : ∀ (z d a b : ℂ), ‖d‖=1 → a ∉ line z d → b ∉ line z d →
       (∃ r∈line z d, dist r a=1 ∨ dist r b=1) → 15/2<dist b a^2 → dist b a^2 ≤ 64 →
       (¬ ∃ t∈BlueEleven.triples, (dist b a^2*t.1-t.2.1)^2=(t.2.2:ℝ)) →
       ∃ c∈line z d, dist b c^2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
        dist a c^2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) (four : ∀ {F : Finset (Finset ℂ)}, F.card ≤ 4 → (∀ X∈F, X.card=4) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R) : (∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
    (∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
    F.card ≤ 7 → ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R) :=
by
  intro Q F hF hsize
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · obtain ⟨A,ha⟩ := h
      obtain ⟨R,hr,hi,hh⟩ := ih (F.erase A) (Finset.erase_ssubset ha)
        (fun B hb => hF B (Finset.mem_erase.mp hb).2)
        ((card_le_card (erase_subset _ _)).trans hsize)
      have hi' : ∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1 := by
        intro x hx y hy
        by_cases e : x = y
        · simp [e]
        · exact hi x hx y hy e
      obtain ⟨z,d,hd,he⟩ := (hF A ha).2
      have hz : z ∈ A := by
        rw [he]
        exact mem_image.mpr ⟨0, by simp, by simp⟩
      by_contra hn
      have ht := p188_ranked_blocker_tree Q F (fun B hb => (hF B hb).1) hn
      obtain ⟨a,b,c,_,_,_,dab,dac,dbc,hsq,_,hsi,hk⟩ :=
        three geom Q F ht (fun B hb => (hF B hb).2) A ha R hr hi' hh hsize
      obtain ⟨U,hu,hui,huh⟩ := extend four hsq hsi (F := F) (fun B hb => (hF B hb).1)
        (by omega) (fun B hb hdis =>
          available a b c B (hF B hb).2 hdis dab dac dbc)
      exact hn ⟨U,hu,fun x hx y hy _ => hui x hx y hy,huh⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩

#print axioms seven
end SevenAlt

