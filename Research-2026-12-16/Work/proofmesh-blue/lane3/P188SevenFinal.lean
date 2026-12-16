import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

namespace BlueFour
def gramZ (i j l V : Int) : Prop :=
  let U := 1+i*j
  let f := V - 1 + l^2
  (2*l*(U+V-3)-(i+j)*f)^2 = (4*U-(i+j)^2)*(4*V*l^2-f^2)
def test (i j l : Int) : Bool :=
  if i = 0 ∨ j = 0 ∨ i = j ∨ l = 0 ∨ l = i ∨ l = j ∨ i+2 < j ∨ j+2 < i then true else
  let U := 1+i*j
  ([0,3,-3] : List Int).all (fun k =>
    let V := U+k
    let f := V-1+l^2
    decide (U ≤ 0 ∨ V ≤ 0 ∨ (2*l*(U+V-3)-(i+j)*f)^2 ≠ (4*U-(i+j)^2)*(4*V*l^2-f^2)))
def line := (List.range 15).map (fun k : Nat => (k:Int)-7)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem alltest : line.all (fun i => line.all (fun j => line.all (test i j))) = true := by
  decide +kernel
theorem line_mem (x : Int) (hx : -7 ≤ x) (hx' : x ≤ 7) : x ∈ line := by
  exact List.mem_map.mpr ⟨(x+7).toNat,List.mem_range.mpr (by omega),by omega⟩
theorem gramInt (i j l V : Int) (hi : -7 ≤ i) (hi' : i ≤ 7) (hj : -7 ≤ j) (hj' : j ≤ 7)
    (hl : -7 ≤ l) (hl' : l ≤ 7) (hin : i ≠ 0) (hjn : j ≠ 0) (hln : l ≠ 0)
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hg : i ≤ j+2) (hg' : j ≤ i+2)
    (hu : 0 < 1+i*j) (hv : 0 < V)
    (hd : V = 1+i*j ∨ V = 1+i*j+3 ∨ V = 1+i*j-3) : ¬ gramZ i j l V := by
  have a := List.all_eq_true.mp alltest i (line_mem i hi hi')
  have b := List.all_eq_true.mp a j (line_mem j hj hj')
  have ht := List.all_eq_true.mp b l (line_mem l hl hl')
  unfold test at ht
  rw [ite_eq_right (by omega)] at ht
  obtain ⟨k,hk,hv'⟩ : ∃ k ∈ ([0,3,-3] : List Int), V = 1+i*j+k := by
    rcases hd with hd|hd|hd
    · exact ⟨0,by simp,by omega⟩
    · exact ⟨3,by simp,by omega⟩
    · exact ⟨-3,by simp,by omega⟩
  have hh := of_decide_eq_true (List.all_eq_true.mp ht k hk)
  subst V
  exact (hh.resolve_left (by omega)).resolve_left (by omega)

end BlueFour
namespace BlueFour
theorem gramReal (i j l : ℤ) (x y u v : ℝ)
    (hi : -7 ≤ i) (hi' : i ≤ 7) (hj : -7 ≤ j) (hj' : j ≤ 7) (hl : -7 ≤ l) (hl' : l ≤ 7)
    (hin : i ≠ 0) (hjn : j ≠ 0) (hln : l ≠ 0) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (ha : (x-i)^2+y^2=1) (hb : (x-j)^2+y^2=1) (hc : (u-l)^2+v^2=1)
    (hd : (x-u)^2+(y-v)^2=3) (hp : 0<x^2+y^2) (hq : 0<u^2+v^2)
    (hh : u^2+v^2=x^2+y^2 ∨ u^2+v^2=x^2+y^2+3 ∨ u^2+v^2=x^2+y^2-3) : False := by
  have hx : 2*x=(i:ℝ)+j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (x-i)^2=(x-j)^2 by linarith) with h|h
    · exact (hij (by exact_mod_cast (show (i:ℝ)=j by linarith))).elim
    · linarith
  have hu : (1:ℝ)+i*j=x^2+y^2 := by
    linear_combination -ha - (i:ℝ)*hx
  have hgap : ((i:ℝ)-j)^2 ≤ 4 := by
    have h : (i:ℝ)-j = -2*(x-i) := by linarith
    rw [h]; nlinarith [sq_nonneg y]
  have hg : i ≤ j+2 := by
    have h : (i:ℝ) ≤ (j:ℝ)+2 := by nlinarith
    exact_mod_cast h
  have hg' : j ≤ i+2 := by
    have h : (j:ℝ) ≤ (i:ℝ)+2 := by nlinarith
    exact_mod_cast h
  obtain ⟨V,hV,hD⟩ : ∃ V : ℤ, (V:ℝ)=u^2+v^2 ∧
      (V=1+i*j ∨ V=1+i*j+3 ∨ V=1+i*j-3) := by
    rcases hh with h|h|h
    · exact ⟨1+i*j,by push_cast; linarith,.inl rfl⟩
    · exact ⟨1+i*j+3,by push_cast; linarith,.inr (.inl rfl)⟩
    · exact ⟨1+i*j-3,by push_cast; linarith,.inr (.inr rfl)⟩
  have hm : 0 < 1+i*j := by exact_mod_cast (show (0:ℝ) < 1+i*j by linarith)
  have hv : 0 < V := by exact_mod_cast (show (0:ℝ) < V by linarith)
  apply gramInt i j l V hi hi' hj hj' hl hl' hin hjn hln hij hli hlj hg hg' hm hv hD
  unfold gramZ
  dsimp only
  have hdot : 1+(i:ℝ)*j+V-3=2*(x*u+y*v) := by nlinarith
  have hf : (V:ℝ)-1+(l:ℝ)^2 = 2*l*u := by nlinarith
  have hr :
      (2*(l:ℝ)*(1+(i:ℝ)*j+V-3)-(i+j:ℝ)*(V-1+(l:ℝ)^2))^2 =
      (4*(1+(i:ℝ)*j)-(i+j:ℝ)^2)*(4*V*(l:ℝ)^2-(V-1+(l:ℝ)^2)^2) := by
    rw [hdot,hf,← hx,hu,hV]
    ring
  exact_mod_cast hr
end BlueFour
namespace BlueFour
theorem gramComplex {D : Finset ℂ} {w f a b d p q r : ℂ}
    (hf : ‖f‖=1) (hD : ∀ t ∈ D, ∃ i : ℕ, i < 8 ∧ t = w + (i:ℂ)*f)
    (hd : d ∈ D) (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D)
    (hpd : p ≠ d) (hqd : q ≠ d) (hrd : r ≠ d)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (ha : a ∉ D) (hb : b ∉ D)
    (hap : dist a p=1) (haq : dist a q=1) (hbr : dist b r=1)
    (hab : dist a b ^ 2 = 3)
    (hΔ : dist d b ^ 2 = dist d a ^ 2 ∨ dist d b ^ 2 = dist d a ^ 2 + 3 ∨ dist d b ^ 2 = dist d a ^ 2 - 3) : False := by
  obtain ⟨n, hn, hdn⟩ := hD d hd
  have point (t : ℂ) (ht : t ∈ D) : ∃ i : ℤ, -7 ≤ i ∧ i ≤ 7 ∧ t = d + (i:ℂ)*f := by
    obtain ⟨m,hm,hmt⟩ := hD t ht
    refine ⟨(m:ℤ)-n,by omega,by omega,?_⟩
    rw [hmt, hdn]; push_cast; ring
  obtain ⟨i,hi,hi',ei⟩ := point p hp
  obtain ⟨j,hj,hj',ej⟩ := point q hq
  obtain ⟨l,hl,hl',el⟩ := point r hr
  have fn : f ≠ 0 := by intro h; simp [h] at hf
  let F (t : ℂ) := (t-d)/f
  have unit (t x : ℂ) (k : ℤ) (ex : x = d + (k:ℂ)*f) (htx : dist t x=1) :
      ((F t).re - (k:ℝ))^2+(F t).im^2=1 := by
    have hh : ‖F t - (k:ℂ)‖ = 1 := by
      rw [show F t - (k:ℂ) = (t-x)/f by unfold F; rw [ex]; field_simp; ring,
          norm_div, hf, div_one, ← dist_eq_norm, htx]
    have h := Complex.normSq_eq_norm_sq (F t - (k:ℂ))
    rw [hh,Complex.normSq_apply] at h
    simpa [pow_two] using h
  have norm (t : ℂ) : dist d t ^ 2 = (F t).re^2+(F t).im^2 := by
    rw [dist_comm,dist_eq_norm]
    have h := Complex.normSq_eq_norm_sq (F t)
    rw [Complex.normSq_apply] at h
    unfold F at *
    rw [norm_div, hf, div_one] at h
    simpa [pow_two] using h.symm
  have sep : ((F a).re-(F b).re)^2+((F a).im-(F b).im)^2=3 := by
    have h := Complex.normSq_eq_norm_sq (F a-F b)
    rw [Complex.normSq_apply] at h
    have eq : ‖F a-F b‖=dist a b := by
      rw [show F a - F b = (a-b)/f by unfold F; ring, norm_div,hf,div_one,dist_eq_norm]
    rw [eq,hab] at h
    simpa [pow_two] using h
  have hda : 0 < dist d a := dist_pos.mpr (by intro h; exact ha (h ▸ hd))
  have hdb : 0 < dist d b := dist_pos.mpr (by intro h; exact hb (h ▸ hd))
  rw [norm a,norm b] at hΔ
  apply gramReal i j l (F a).re (F a).im (F b).re (F b).im hi hi' hj hj' hl hl'
  · intro h; apply hpd; simpa [h] using ei
  · intro h; apply hqd; simpa [h] using ej
  · intro h; apply hrd; simpa [h] using el
  · intro h; apply hpq; rw [ei,ej,h]
  · intro h; apply hrp; rw [el,ei,h]
  · intro h; apply hrq; rw [el,ej,h]
  · exact unit a p i ei hap
  · exact unit a q j ej haq
  · exact unit b r l el hbr
  · exact sep
  · rw [← norm a]; exact sq_pos_of_pos hda
  · rw [← norm b]; exact sq_pos_of_pos hdb
  · exact hΔ

end BlueFour


theorem fourBlockInt (i j k l : ℤ) (hi : 0 ≤ i) (hik : i < j) (hj : j < 8)
    (hk : 0 ≤ k) (hkl : k < l) (hl : l < 8) (hij : j ≤ i+2) (hkl' : l ≤ k+2)
    (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) (h4 : j ≠ l) :
    ((i+j-k-l)^2 + (4-(j-i)^2) + (4-(l-k)^2) - 12)^2 ≠ 4*(4-(j-i)^2)*(4-(l-k)^2) := by
  intro hh
  let M := i+j-k-l
  have sq12 : M^2 ≠ 12 := by
    intro h
    rcases (show M ≤ -4 ∨ (-3 ≤ M ∧ M ≤ 3) ∨ 4 ≤ M by omega) with h' | h' | h'
    · nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ M+3 by omega) (show 0 ≤ 3-M by omega)]
    · nlinarith
  have sq9 : M^2 = 9 → M = 3 ∨ M = -3 := by
    intro h
    have he : (M-3)*(M+3) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h'|h' <;> omega
  change (M^2 + (4-(j-i)^2) + (4-(l-k)^2) - 12)^2 = _ at hh
  have hx : j-i = 1 ∨ j-i = 2 := by omega
  have hy : l-k = 1 ∨ l-k = 2 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at hh <;> norm_num at hh
  · have hp : M^2 * (M^2-12) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h|h
    · have h0 : M = 0 := by nlinarith
      unfold M at h0
      omega
    · exact sq12 (by omega)
  · have he := sq9 (by nlinarith)
    unfold M at he
    omega
  · have he := sq9 (by nlinarith)
    unfold M at he
    omega
  · exact sq12 (by nlinarith)

theorem fourBlock {D : Finset ℂ} {z e a b : ℂ} (he : ‖e‖ = 1)
    (hD : ∀ p ∈ D, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e)
    (ha : a ∉ D) (hb : b ∉ D) (hab : dist a b ^ 2 = 3) :
    (D.filter (fun p => dist a p = 1 ∨ dist b p = 1)).card ≤ 3 := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*e
  let f (s : ℂ) := (s-z)/e
  let B (s : ℂ) := D.filter (fun t => dist s t = 1)
  have he' : e ≠ 0 := by intro hf; simp [hf] at he
  have unit : ∀ s : ℂ, ∀ i : ℕ, dist s (p i) = 1 →
      ((f s).re - (i:ℝ))^2 + (f s).im^2 = 1 := by
    intro s i hi
    have hh : ‖(s-z)/e - (i:ℂ)‖ = 1 := by
      rw [show (s-z)/e - (i:ℂ) = (s - (z+(i:ℂ)*e))/e by field_simp; ring,
        norm_div, he, div_one, ← dist_eq_norm]
      exact hi
    have ht := Complex.normSq_eq_norm_sq ((s-z)/e - (i:ℂ))
    rw [hh, Complex.normSq_apply] at ht
    simpa [pow_two,f] using ht
  have pair : ∀ s : ℂ, 2 ≤ (B s).card →
      ∃ i j : ℕ, i < j ∧ j < 8 ∧ j ≤ i+2 ∧ B s = {p i,p j} ∧
        2*(f s).re = (i:ℝ)+j ∧ 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
    intro s hs
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    obtain ⟨i,hi,hix⟩ := hD x (Finset.mem_filter.mp hx).1
    obtain ⟨j,hj,hjy⟩ := hD y (Finset.mem_filter.mp hy).1
    have hij : i ≠ j := by intro h; exact hxy (hix.trans ((congrArg p h).trans hjy.symm))
    have hex : ∃ i j : ℕ, i < j ∧ j < 8 ∧ p i ∈ B s ∧ p j ∈ B s := by
      rw [hix] at hx
      rw [hjy] at hy
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,hj,hx,hy⟩
      · exact ⟨j,i,h,hi,hy,hx⟩
    obtain ⟨i,j,hij,hj,hi',hj'⟩ := hex
    have ui := unit s i (Finset.mem_filter.mp hi').2
    have uj := unit s j (Finset.mem_filter.mp hj').2
    have hxx : 2*(f s).re = (i:ℝ)+j := by
      have hl : (i:ℝ) < j := by exact_mod_cast hij
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (i:ℝ))^2 =
        ((f s).re - (j:ℝ))^2 by linarith) with h|h <;> linarith
    have hyy : 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
      have hx' : (f s).re = ((i:ℝ)+j)/2 := by linarith
      rw [hx'] at ui
      linarith
    have hgap : j ≤ i+2 := by
      have hl : (j:ℝ) ≤ i+2 := by nlinarith [sq_nonneg (f s).im]
      exact_mod_cast hl
    refine ⟨i,j,hij,hj,hgap,?_,hxx,hyy⟩
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨k,hk,rfl⟩ := hD t (Finset.mem_filter.mp ht).1
      have uk := unit s k (Finset.mem_filter.mp ht).2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (k:ℝ))^2 =
        ((f s).re - (i:ℝ))^2 by linarith) with h|h
      · left
        exact congrArg p (show k = i by exact_mod_cast (show (k:ℝ) = i by linarith))
      · right
        exact congrArg p (show k = j by exact_mod_cast (show (k:ℝ) = j by linarith))
    · rintro (rfl|rfl)
      · exact hi'
      · exact hj'
  have hsmall : ∀ s : ℂ, (B s).card ≤ 2 := by
    intro s
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,j,_,_,_,hset,_⟩ := pair s h
      rw [hset]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · omega
  have hu : D.filter (fun p => dist a p = 1 ∨ dist b p = 1) = B a ∪ B b := by
    ext t
    simp only [B,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [hu]
  by_contra hn
  have hc := Finset.card_union_add_card_inter (B a) (B b)
  have ca := hsmall a
  have cb := hsmall b
  obtain ⟨i,j,hij,hj,hgap,hA,hx,hy⟩ := pair a (by omega)
  obtain ⟨k,l,hkl,hl,hgap',hB,hu,hv⟩ := pair b (by omega)
  have hnone : B a ∩ B b = ∅ := Finset.card_eq_zero.mp (by omega)
  have hne : ∀ r s : ℕ, r = i ∨ r = j → s = k ∨ s = l → r ≠ s := by
    intro r s hr hs heq
    subst s
    have hmem : p r ∈ B a ∩ B b := by
      rw [hA,hB]
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨hr.imp (congrArg p) (congrArg p),hs.imp (congrArg p) (congrArg p)⟩
    simp [hnone] at hmem
  have H := fourBlockInt i j k l (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by exact_mod_cast hne i k (.inl rfl) (.inl rfl))
    (by exact_mod_cast hne i l (.inl rfl) (.inr rfl))
    (by exact_mod_cast hne j k (.inr rfl) (.inl rfl))
    (by exact_mod_cast hne j l (.inr rfl) (.inr rfl))
  have hd : ((f a).re - (f b).re)^2 + ((f a).im - (f b).im)^2 = 3 := by
    have hdist : dist a b = ‖f a - f b‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right,norm_div,he,div_one,dist_eq_norm]
    rw [hdist,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hab
    simpa only [sq] using hab
  have hR : (((i:ℝ)+j-k-l)^2 + (4-((j:ℝ)-i)^2) + (4-((l:ℝ)-k)^2) - 12)^2 =
      4*(4-((j:ℝ)-i)^2)*(4-((l:ℝ)-k)^2) := by
    rw [← hy,← hv,show (i:ℝ)+j-k-l = 2*((f a).re-(f b).re) by linarith]
    rw [show (2*((f a).re-(f b).re))^2 + 4*(f a).im^2 + 4*(f b).im^2 - 12 =
      8*(f a).im*(f b).im by linarith only [hd]]
    ring
  apply H
  exact_mod_cast hR


namespace BlueFour
open Finset
theorem hitsTwo {D : Finset ℂ} {z e : ℂ} (he : ‖e‖=1) (hD : ∀ p ∈ D, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e) : ∀ s : ℂ, (D.filter (fun t => dist s t = 1)).card ≤ 2 := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*e
  let f (s : ℂ) := (s-z)/e
  let B (s : ℂ) := D.filter (fun t => dist s t = 1)
  have he' : e ≠ 0 := by intro hf; simp [hf] at he
  have unit : ∀ s : ℂ, ∀ i : ℕ, dist s (p i) = 1 →
      ((f s).re - (i:ℝ))^2 + (f s).im^2 = 1 := by
    intro s i hi
    have hh : ‖(s-z)/e - (i:ℂ)‖ = 1 := by
      rw [show (s-z)/e - (i:ℂ) = (s - (z+(i:ℂ)*e))/e by field_simp; ring,
        norm_div, he, div_one, ← dist_eq_norm]
      exact hi
    have ht := Complex.normSq_eq_norm_sq ((s-z)/e - (i:ℂ))
    rw [hh, Complex.normSq_apply] at ht
    simpa [pow_two,f] using ht
  have pair : ∀ s : ℂ, 2 ≤ (B s).card →
      ∃ i j : ℕ, i < j ∧ j < 8 ∧ j ≤ i+2 ∧ B s = {p i,p j} ∧
        2*(f s).re = (i:ℝ)+j ∧ 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
    intro s hs
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    obtain ⟨i,hi,hix⟩ := hD x (Finset.mem_filter.mp hx).1
    obtain ⟨j,hj,hjy⟩ := hD y (Finset.mem_filter.mp hy).1
    have hij : i ≠ j := by intro h; exact hxy (hix.trans ((congrArg p h).trans hjy.symm))
    have hex : ∃ i j : ℕ, i < j ∧ j < 8 ∧ p i ∈ B s ∧ p j ∈ B s := by
      rw [hix] at hx
      rw [hjy] at hy
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,hj,hx,hy⟩
      · exact ⟨j,i,h,hi,hy,hx⟩
    obtain ⟨i,j,hij,hj,hi',hj'⟩ := hex
    have ui := unit s i (Finset.mem_filter.mp hi').2
    have uj := unit s j (Finset.mem_filter.mp hj').2
    have hxx : 2*(f s).re = (i:ℝ)+j := by
      have hl : (i:ℝ) < j := by exact_mod_cast hij
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (i:ℝ))^2 =
        ((f s).re - (j:ℝ))^2 by linarith) with h|h <;> linarith
    have hyy : 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
      have hx' : (f s).re = ((i:ℝ)+j)/2 := by linarith
      rw [hx'] at ui
      linarith
    have hgap : j ≤ i+2 := by
      have hl : (j:ℝ) ≤ i+2 := by nlinarith [sq_nonneg (f s).im]
      exact_mod_cast hl
    refine ⟨i,j,hij,hj,hgap,?_,hxx,hyy⟩
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨k,hk,rfl⟩ := hD t (Finset.mem_filter.mp ht).1
      have uk := unit s k (Finset.mem_filter.mp ht).2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (k:ℝ))^2 =
        ((f s).re - (i:ℝ))^2 by linarith) with h|h
      · left
        exact congrArg p (show k = i by exact_mod_cast (show (k:ℝ) = i by linarith))
      · right
        exact congrArg p (show k = j by exact_mod_cast (show (k:ℝ) = j by linarith))
    · rintro (rfl|rfl)
      · exact hi'
      · exact hj'
  have hsmall : ∀ s : ℂ, (B s).card ≤ 2 := by
    intro s
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,j,_,_,_,hset,_⟩ := pair s h
      rw [hset]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · omega
  exact hsmall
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


end BlueFour

theorem mirrorDelta {X : Finset ℂ} {z e a b d x y r s : ℂ} (he : ‖e‖ = 1)
    (hx : ∀ p ∈ X, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e)
    (xX : x∈X) (yX : y∈X) (rX : r∈X) (sX : s∈X) (hxy : x ≠ y) (hrs : r ≠ s)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby' : dist b y=1)
    (hdr : dist d r=1) (hds : dist d s=1) :
    dist d b ^ 2 = dist d a ^ 2 ∨ dist d b ^ 2 = dist d a ^ 2 + 3 ∨
      dist d b ^ 2 = dist d a ^ 2 - 3 := by
  let p (i : ℕ) := z+(i:ℂ)*e
  let f (s : ℂ) := (s-z)/e
  have he' : e ≠ 0 := by intro hf; simp [hf] at he
  have unit : ∀ s : ℂ, ∀ i : ℕ, dist s (p i) = 1 →
      ((f s).re - (i:ℝ))^2 + (f s).im^2 = 1 := by
    intro s i hi
    have hh : ‖(s-z)/e - (i:ℂ)‖ = 1 := by
      rw [show (s-z)/e - (i:ℂ) = (s - (z+(i:ℂ)*e))/e by field_simp; ring,
        norm_div, he, div_one, ← dist_eq_norm]
      exact hi
    have ht := Complex.normSq_eq_norm_sq ((s-z)/e - (i:ℂ))
    rw [hh, Complex.normSq_apply] at ht
    simpa [pow_two,f] using ht
  have pair : ∀ t : ℂ, ∀ i j : ℕ, i ≠ j → dist t (p i) = 1 → dist t (p j) = 1 →
      2*(f t).re = (i:ℝ)+j ∧ 4*(f t).im^2 = 4-((j:ℝ)-i)^2 ∧
      ((f t).im = 0 ∨ (f t).im^2 = 3/4) := by
    intro t i j hij hi hj
    have ui := unit t i hi
    have uj := unit t j hj
    have hxx : 2*(f t).re = (i:ℝ)+j := by
      have hl : (i:ℝ) ≠ j := by exact_mod_cast hij
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f t).re - (i:ℝ))^2 =
        ((f t).re - (j:ℝ))^2 by linarith) with h|h
      · exact (hl (by linarith)).elim
      · linarith
    have hyy : 4*(f t).im^2 = 4-((j:ℝ)-i)^2 := by
      have hx' : (f t).re = ((i:ℝ)+j)/2 := by linarith
      rw [hx'] at ui
      linarith
    refine ⟨hxx,hyy,?_⟩
    have hgap : j ≤ i+2 := by
      have hl : (j:ℝ) ≤ i+2 := by nlinarith [sq_nonneg (f t).im]
      exact_mod_cast hl
    have hgap' : i ≤ j+2 := by
      have hl : (i:ℝ) ≤ j+2 := by nlinarith [sq_nonneg (f t).im]
      exact_mod_cast hl
    rcases (show j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 by omega) with h|h|h|h
    · right; rw [h] at hyy; push_cast at hyy; linarith
    · right; rw [h] at hyy; push_cast at hyy; linarith
    · left; rw [h] at hyy; push_cast at hyy; nlinarith
    · left; rw [h] at hyy; push_cast at hyy; nlinarith
  obtain ⟨i,_,rfl⟩ := hx x xX
  obtain ⟨j,_,rfl⟩ := hx y yX
  obtain ⟨k,_,rfl⟩ := hx r rX
  obtain ⟨l,_,rfl⟩ := hx s sX
  have hij : i ≠ j := fun h => hxy (congrArg p h)
  have hkl : k ≠ l := fun h => hrs (congrArg p h)
  obtain ⟨ar,ai,at'⟩ := pair a i j hij hax hay
  obtain ⟨br,bi,_⟩ := pair b i j hij hbx hby'
  obtain ⟨_,_,dt⟩ := pair d k l hkl hdr hds
  have hdist : ∀ t : ℂ, dist d t ^ 2 = ((f d).re-(f t).re)^2+((f d).im-(f t).im)^2 := by
    intro t
    have heq : dist d t = ‖f d - f t‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, he, div_one, dist_eq_norm]
    rw [heq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [sq]
  rw [hdist b,hdist a,show (f b).re=(f a).re by linarith]
  have hs : (f b).im^2 = (f a).im^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · left; rw [h]
  rw [h]
  rcases at' with h0|h0
  · left; rw [h0]; ring
  rcases dt with h1|h1
  · left; rw [h1]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h0.symm) with h2|h2
  · right; left; rw [h2]; linarith
  · right; right; rw [h2]; linarith


namespace BlueFour
open Finset
theorem gridOf {X : Finset ℂ} {z e : ℂ} (he : ‖e‖=1)
    (hx : ∀ p ∈ X, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e) : Grid X := by
  intro x hx' y hy'
  obtain ⟨i,_,rfl⟩ := hx x hx'
  obtain ⟨j,_,rfl⟩ := hx y hy'
  refine ⟨((i:ℤ)-j).natAbs, ?_⟩
  rw [dist_eq_norm,show z+(i:ℂ)*e-(z+(j:ℂ)*e) = (((i:ℤ)-j : ℤ):ℂ)*e by push_cast; ring,
    norm_mul,he,mul_one]
  generalize (i:ℤ) - (j:ℤ) = k
  simp

theorem threeBlocked {A B : Finset ℂ} (ha : A.card ≤ 2) (hb : B.card ≤ 2)
    (hu : 3 ≤ (A ∪ B).card) :
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∃ r ∈ B, r ≠ p ∧ r ≠ q) ∨
    (∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ ∃ r ∈ A, r ≠ p ∧ r ≠ q) := by
  have aux (S T : Finset ℂ) (hs : 2 ≤ S.card) (hu' : 3 ≤ (S ∪ T).card)
      (h2 : S.card ≤ 2) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ r ∈ T, r ≠ p ∧ r ≠ q := by
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hs
    have hn : ¬ T ⊆ S := by
      intro ht
      rw [union_eq_left.mpr ht] at hu'
      omega
    obtain ⟨r,hr,hr'⟩ := not_subset.mp hn
    exact ⟨p,hp,q,hq,hpq,r,hr,fun h => hr' (h.symm ▸ hp),fun h => hr' (h.symm ▸ hq)⟩
  have h := card_union_le A B
  by_cases hA : 2 ≤ A.card
  · exact .inl (aux A B hA hu ha)
  · exact .inr (aux B A (by omega) (by rwa [union_comm]) hb)
end BlueFour

theorem mirrorFinish {X D : Finset ℂ} {z e w f a b x y : ℂ} (he : ‖e‖=1) (hf : ‖f‖=1)
    (hx : ∀ p ∈ X, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e)
    (hd : ∀ p ∈ D, ∃ i : ℕ, i < 8 ∧ p = w + (i:ℂ)*f)
    (hX : X.card=4) (hD : D.card=4) (ha : a∉D) (hb : b∉D) (xX : x∈X) (yX : y∈X)
    (hxy : x≠y) (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1)
    (hby' : dist b y=1) (hab : dist a b ^ 2=3) :
    ∃ r∈X, ∃ d∈D, dist a r ≠ 1 ∧ dist b r ≠ 1 ∧ dist a d ≠ 1 ∧ dist b d ≠ 1 ∧ dist r d ≠ 1 := by
  classical
  let hit (U : Finset ℂ) (c : ℂ) := U.filter (fun t => dist c t = 1)
  have pair (c : ℂ) (hx' : dist c x = 1) (hy' : dist c y = 1) : hit X c = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨xX,hx'⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨yX,hy'⟩)⟩
    · rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      exact BlueFour.hitsTwo he hx c
  have hcard : (X \ {x,y}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (show ({x,y} : Finset ℂ) ⊆ X from Finset.insert_subset_iff.mpr ⟨xX, Finset.singleton_subset_iff.mpr yX⟩),hX,Finset.card_insert_of_notMem (by simp [hxy]),Finset.card_singleton]
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp (show 1 < (X \ {x,y}).card by omega)
  have anon (t : ℂ) (ht : t ∈ X \ {x,y}) : t ∈ X ∧ dist a t ≠ 1 ∧ dist b t ≠ 1 := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp ht
    refine ⟨h1,?_,?_⟩
    · intro h; apply h2; rw [← pair a hax hay]; exact Finset.mem_filter.mpr ⟨h1,h⟩
    · intro h; apply h2; rw [← pair b hbx hby']; exact Finset.mem_filter.mpr ⟨h1,h⟩
  obtain ⟨rX,har,hbr⟩ := anon r hr
  obtain ⟨sX,has,hbs⟩ := anon s hs
  let G := hit D a ∪ hit D b
  have hsub : G ⊆ D := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hG : G.card ≤ 3 := by
    have eq : G = D.filter (fun p => dist a p = 1 ∨ dist b p = 1) := by
      ext t; simp only [G,hit,Finset.mem_union,Finset.mem_filter]; tauto
    rw [eq]
    exact fourBlock hf hd ha hb hab
  have hc := Finset.card_sdiff_of_subset hsub
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp (show 0 < (D \ G).card by omega)
  by_contra hn
  have forced (t : ℂ) (ht : t ∈ D \ G) :
      t ∈ D ∧ dist a t ≠ 1 ∧ dist b t ≠ 1 ∧ dist t r = 1 ∧ dist t s = 1 := by
    obtain ⟨htD,hout⟩ := Finset.mem_sdiff.mp ht
    have hat : dist a t ≠ 1 := fun h => hout (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨htD,h⟩)))
    have hbt : dist b t ≠ 1 := fun h => hout (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨htD,h⟩)))
    refine ⟨htD,hat,hbt,?_,?_⟩
    · rw [dist_comm]; by_contra h; exact hn ⟨r,rX,t,htD,har,hbr,hat,hbt,h⟩
    · rw [dist_comm]; by_contra h; exact hn ⟨s,sX,t,htD,has,hbs,hat,hbt,h⟩
  obtain ⟨dD,had,hbd,hdr,hds⟩ := forced d hd'
  have h1 : (D \ G).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨iD,_,_,hir,his⟩ := forced i hi
    obtain ⟨jD,_,_,hjr,hjs⟩ := forced j hj
    exact BlueFour.shared (BlueFour.gridOf he hx) (BlueFour.gridOf hf hd) rX sX hrs iD jD hir his hjr hjs
  have h3 : 3 ≤ G.card := by omega
  have applyG (a' b' : ℂ) (ha' : a' ∉ D) (hb' : b' ∉ D) (had' : dist a' d ≠ 1)
      (hbd' : dist b' d ≠ 1) (ha'x : dist a' x=1) (ha'y : dist a' y=1)
      (hb'x : dist b' x=1) (hb'y : dist b' y=1) (hab' : dist a' b' ^ 2 = 3)
      (ht : ∃ p ∈ hit D a', ∃ q ∈ hit D a', p ≠ q ∧ ∃ t ∈ hit D b', t ≠ p ∧ t ≠ q) : False := by
    obtain ⟨p,hp,q,hq,hpq,t,ht,htp,htq⟩ := ht
    obtain ⟨pD,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨qD,hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨tD,ht'⟩ := Finset.mem_filter.mp ht
    have hΔ := mirrorDelta he hx xX yX rX sX hxy hrs ha'x ha'y hb'x hb'y hdr hds
    exact BlueFour.gramComplex hf hd dD pD qD tD
      (fun h => had' (h ▸ hp')) (fun h => had' (h ▸ hq')) (fun h => hbd' (h ▸ ht'))
      hpq htp htq ha' hb' hp' hq' ht' hab' hΔ
  rcases BlueFour.threeBlocked (BlueFour.hitsTwo hf hd a) (BlueFour.hitsTwo hf hd b) h3 with h|h
  · exact applyG a b ha hb had hbd hax hay hbx hby' hab h
  · exact applyG b a hb ha hbd had hbx hby' hax hay (by rwa [dist_comm]) h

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

def Tri (A B C : Finset ℂ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, dist a b ≠ 1 ∧ dist a c ≠ 1 ∧ dist b c ≠ 1

noncomputable def doubleSet (A W : Finset ℂ) : Finset ℂ := by
  classical
  exact W.filter fun u => 1 < (A.filter fun x => dist u x = 1).card

lemma free {A : Finset ℂ} (hA : Row A) (a : ℂ) : ∃ x ∈ A, dist a x ≠ 1 := by
  by_contra! hn
  obtain ⟨_,_,x,hx,y,hy,_,hf⟩ := hA
  have ha := hf a (hn x hx) (hn y hy)
  simpa using hn a ha

lemma separate {A B C : Finset ℂ} (hC : Row C) (hn : ¬ Tri A B C) : Disjoint A B := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨c,hc,he⟩ := free hC a
  exact hn ⟨a,ha,a,hb,c,hc,by simp,he,he⟩


lemma cyclic {A B C : Finset ℂ} (hn : ¬Tri A B C) : ¬Tri B C A := by
  rintro ⟨b,hb,c,hc,a,ha,hbc,hba,hca⟩
  exact hn ⟨a,ha,b,hb,c,hc,by rwa [dist_comm],by rwa [dist_comm],hbc⟩

lemma doubleCover {A B C : Finset ℂ} (hB : Row B) (hC : Row C) (hn : ¬Tri A B C)
    {a : ℂ} (ha : a ∈ A) :
    a ∈ doubleSet B (C ∪ A) ∨ a ∈ doubleSet C (A ∪ B) := by
  classical
  by_contra! hh
  have hl : ∀ (W U : Finset ℂ), Row W → a ∈ U → a ∉ doubleSet W U →
      ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ dist a u ≠ 1 ∧ dist a v ≠ 1 := by
    intro W U hw hu hbad
    have hle : (W.filter fun x => dist a x = 1).card ≤ 1 :=
      le_of_not_gt fun hh' => hbad (mem_filter.mpr ⟨hu,hh'⟩)
    have hcnt := card_filter_add_card_filter_not (s := W) (fun x => dist a x = 1)
    rw [hw.2.1] at hcnt
    obtain ⟨u,hu',v,hv',hne⟩ := one_lt_card.mp
      (show 1 < (W.filter fun x => ¬ dist a x = 1).card by omega)
    exact ⟨u,(mem_filter.mp hu').1,v,(mem_filter.mp hv').1,hne,
      (mem_filter.mp hu').2,(mem_filter.mp hv').2⟩
  obtain ⟨x,hx,y,hy,hxy,ax,ay⟩ := hl B (C ∪ A) hB (mem_union_right _ ha) hh.1
  obtain ⟨u,hu,v,hv,huv,au,av⟩ := hl C (A ∪ B) hC (mem_union_left _ ha) hh.2
  have e : ∀ b ∈ B, ∀ c ∈ C, dist a b ≠ 1 → dist a c ≠ 1 → dist b c = 1 := by
    intro b hb c hc hab hac
    exact Classical.byContradiction fun hbc => hn ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  exact hxy (shared hC.1 hB.1 hu hv huv hx hy (e _ hx _ hu ax au) (e _ hx _ hv ax av)
    (e _ hy _ hu ay au) (e _ hy _ hv ay av))

lemma unique {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C)
    (hn : ¬Tri A B C) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ((B ∪ C).filter (fun p => dist p x=1 ∧ dist p y=1)).card ≤ 1 := by
  have hcros : ∀ a ∈ B, ∀ b ∈ C, dist a x=1 → dist a y=1 → dist b x=1 → dist b y=1 → False := by
    intro a ha b hb ax ay bx by'
    have hd : dist a b ≠ 1 := by
      rcases centers hA.1 hx hy hxy ax ay bx by' with he|he
      · simp [he]
      · intro hh; rw [hh] at he; norm_num at he
    obtain ⟨z,hz,haz⟩ := free hA a
    have hzx : z ≠ x := by rintro rfl; contradiction
    have hzy : z ≠ y := by rintro rfl; contradiction
    have hfill : A = {x,y,z} := by
      symm
      apply eq_of_subset_of_card_le
      · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz)
      · rw [hA.2.1,card_insert_of_notMem (by simp [hxy,Ne.symm hzx]),
          card_insert_of_notMem (by simp [Ne.symm hzy]),card_singleton]
    have hbz : dist b z ≠ 1 := by
      obtain ⟨w,hw,hw'⟩ := free hA b
      rw [hfill] at hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · contradiction
      · contradiction
      · exact hw'
    exact hn ⟨z,hz,a,ha,b,hb,by rwa [dist_comm],by rwa [dist_comm],hd⟩
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hab,ax,ay⟩ := mem_filter.mp ha
  obtain ⟨hbb,bx,by'⟩ := mem_filter.mp hb
  rcases mem_union.mp hab with ha'|ha' <;> rcases mem_union.mp hbb with hb'|hb'
  · exact shared hA.1 hB.1 hx hy hxy ha' hb' ax ay bx by'
  · exact (hcros a ha' b hb' ax ay bx by').elim
  · exact (hcros b hb' a ha' bx by' ax ay).elim
  · exact shared hA.1 hC.1 hx hy hxy ha' hb' ax ay bx by'


lemma bound {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C)
    (hn : ¬Tri A B C) : (doubleSet A (B ∪ C)).card ≤ 2 := by
  classical
  obtain ⟨x,hx,y,hy,hxy,he⟩ := hA.2.2
  have hh : ({x,y} : Finset ℂ).card < A.card := by
    rw [hA.2.1,card_insert_of_notMem (by simp [hxy]),card_singleton]; decide
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_insert,mem_singleton,not_or] at hzn
  have hfill : A = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz)
    · rw [hA.2.1,card_insert_of_notMem (by simp [hxy,Ne.symm hzn.1]),
        card_insert_of_notMem (by simp [Ne.symm hzn.2]),card_singleton]
  let P := fun a : ℂ => (B ∪ C).filter (fun p => dist p a=1 ∧ dist p z=1)
  have hsub : doubleSet A (B ∪ C) ⊆ P x ∪ P y := by
    intro u hu
    obtain ⟨hw,hk⟩ := mem_filter.mp hu
    have huA : u ∉ A := by
      intro h
      rcases mem_union.mp hw with hb|hc
      · exact disjoint_left.mp (separate hC hn) h hb
      · exact disjoint_left.mp (separate hB (cyclic (cyclic hn))) hc h
    have hnot : ¬(dist u x = 1 ∧ dist u y = 1) := fun ha => huA (he u ha.1 ha.2)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hk
    obtain ⟨hi',ui⟩ := mem_filter.mp hi
    obtain ⟨hj',uj⟩ := mem_filter.mp hj
    rw [hfill] at hi' hj'
    simp only [mem_insert,mem_singleton] at hi' hj'
    rw [mem_union]
    simp only [P,mem_filter]
    rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
      first | exact (hij rfl).elim | exact (hnot ⟨ui,uj⟩).elim | exact (hnot ⟨uj,ui⟩).elim |
        exact .inl ⟨hw,ui,uj⟩ | exact .inr ⟨hw,ui,uj⟩ |
        exact .inl ⟨hw,uj,ui⟩ | exact .inr ⟨hw,uj,ui⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (unique hA hB hC hn hx hz (Ne.symm hzn.1)) (unique hA hB hC hn hy hz (Ne.symm hzn.2))))

theorem transversal {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C) :
    Tri A B C := by
  classical
  by_contra hn
  have hn' := cyclic hn
  have hn'' := cyclic hn'
  let X := doubleSet A (B ∪ C)
  let Y := doubleSet B (C ∪ A)
  let Z := doubleSet C (A ∪ B)
  have hs : A ∪ B ∪ C ⊆ X ∪ Y ∪ Z := by
    intro a ha
    simp only [mem_union] at ha ⊢
    rcases ha with (ha | hb) | hc
    · exact (doubleCover hB hC hn ha).elim (fun h => .inl (.inr h)) Or.inr
    · exact (doubleCover hC hA hn' hb).elim Or.inr (fun h => .inl (.inl h))
    · exact .inl (doubleCover hA hB hn'' hc)
  have he : (A ∪ B ∪ C).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(separate hB hn'').symm,separate hA hn'⟩),
        card_union_of_disjoint (separate hC hn), hA.2.1,hB.2.1,hC.2.1]
  have hx : X.card ≤ 2 := bound hA hB hC hn
  have hy : Y.card ≤ 2 := bound hB hC hA hn'
  have hz : Z.card ≤ 2 := bound hC hA hB hn''
  have hle := (card_le_card hs).trans (card_union_le (X ∪ Y) Z)
  have hh := card_union_le X Y
  omega

open Finset
lemma mirrorCount {W X : Finset ℂ} (hX : X.card = 4)
    (hg : ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d)
    (h : ∀ a∈W, a∉X ∧ ∃ x∈X, ∃ y∈X, x≠y ∧ dist a x=1 ∧ dist a y=1)
    (hn : ∀ a∈W, ∀ b∈W, a≠b → ∀ x∈X, ∀ y∈X, x≠y →
      dist a x=1 → dist a y=1 → dist b x=1 → dist b y=1 → False) : W.card ≤ 3 := by
  classical
  obtain ⟨z,d,hd,hg⟩ := hg
  choose! f _ hf using hg
  have dist_le (x y : ℂ) (hx : x∈X) (hy : y∈X) (he : f x ≤ f y) :
      dist x y = ((f y - f x : ℕ) : ℝ) := by
    rw [dist_comm, dist_eq_norm, show y-x = ((f y-f x:ℕ):ℂ)*d by
      rw [Nat.cast_sub he]
      linear_combination (hf y hy) - (hf x hx), norm_mul, Complex.norm_natCast, hd, mul_one]
  have direct (a : ℂ) (ha : a∈W) :
      ∃ x∈X, ∃ y∈X, f x < f y ∧ dist a x=1 ∧ dist a y=1 := by
    obtain ⟨_,x,hx,y,hy,hxy,hax,hay⟩ := h a ha
    rcases lt_trichotomy (f x) (f y) with hl|hl|hl
    · exact ⟨x,hx,y,hy,hl,hax,hay⟩
    · exact absurd ((hf x hx).trans (by rw [hl]; exact (hf y hy).symm)) hxy
    · exact ⟨y,hy,x,hx,hl,hay,hax⟩
  have noMid (a x u y : ℂ) (ha : a∈W) (hx : x∈X) (hu : u∈X) (hy : y∈X)
      (hl : f x < f u) (hr : f u < f y) (hax : dist a x=1) (hay : dist a y=1) : False := by
    have H := dist_triangle x a y
    rw [dist_comm x a, hax,hay,dist_le x y hx hy (by omega)] at H
    have h2 : f y - f x ≤ 2 := by exact_mod_cast (show ((f y-f x:ℕ):ℝ)≤2 by linarith)
    have e : f y - f x = 2 := by omega
    have hz := mid hax hay (by rw [dist_le x y hx hy (by omega),e]; norm_num)
    have hm : ((f x):ℂ) + (f y:ℂ)=2*(f u:ℂ) := by exact_mod_cast (show f x+f y=2*f u by omega)
    have hau : a=u := by
      linear_combination hz / 2 + (hf x hx) / 2 + (hf y hy) / 2 - (hf u hu) + d * hm / 2
    exact (h a ha).1 (hau.symm ▸ hu)
  choose! l hl r hr hs hax hay using direct
  have inj : Set.InjOn l W := by
    intro a ha b hb he
    change l a = l b at he
    have h1 := hs a ha
    have h2 := hs b hb
    rw [←he] at h2
    have h3 := hax b hb
    rw [←he] at h3
    rcases lt_trichotomy (f (r a)) (f (r b)) with hlt|heq|hgt
    · exact False.elim (noMid b _ _ _ hb (hl a ha) (hr a ha) (hr b hb) h1 hlt h3 (hay b hb))
    · have eq : r a=r b := (hf _ (hr a ha)).trans (by rw [heq]; exact (hf _ (hr b hb)).symm)
      by_contra hab
      exact hn a ha b hb hab _ (hl a ha) _ (hr a ha) (by intro H; rw [H] at h1; omega)
        (hax a ha) (hay a ha) h3 (by rw [eq]; exact hay b hb)
    · exact False.elim (noMid a _ _ _ ha (hl a ha) (hr b hb) (hr a ha) h2 hgt (hax a ha) (hay a ha))
  have hlt : W.image l ⊂ X := by
    refine ⟨image_subset_iff.mpr hl, ?_⟩
    intro he
    obtain ⟨m,hm,hmax⟩ := exists_max_image X f (card_pos.mp (by omega))
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (he hm)
    exact (not_lt_of_ge (hmax _ (hr a ha))) (hs a ha)
  have hcard := card_lt_card hlt
  rw [card_image_of_injOn inj,hX] at hcard
  omega
theorem mirrors {F : Finset (Finset ℂ)} (hf : F.card=4) (hs : ∀ X∈F, X.card=4)
    (hg : ∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d)
    (hdis : ∀ X∈F, ∀ Y∈F, X≠Y → Disjoint X Y)
    (h : ∀ a∈F.biUnion id, ∃ X∈F, a∉X ∧ ∃ x∈X, ∃ y∈X, x≠y ∧ dist a x=1 ∧ dist a y=1) :
    ∃ X∈F, ∃ a∈F.biUnion id, ∃ b∈F.biUnion id, a∉X ∧ b∉X ∧ a≠b ∧ ∃ x∈X, ∃ y∈X,
      x≠y ∧ dist a x=1 ∧ dist a y=1 ∧ dist b x=1 ∧ dist b y=1 := by
  classical
  by_contra hn
  let W := F.biUnion id
  choose! t ht hp using h
  let K (X : Finset ℂ) := W.filter fun a => t a = X
  have hk (X : Finset ℂ) (hX : X∈F) : (K X).card ≤ 3 := by
    have hv (a : ℂ) (ha : a∈K X) := mem_filter.mp ha
    apply mirrorCount (hs X hX) (hg X hX)
    · intro a ha; rw [←(hv a ha).2]; exact hp a (hv a ha).1
    · intro a ha b hb hab x hx y hy hxy hax hay hbx hby
      exact hn ⟨X,hX,a,(hv a ha).1,b,(hv b hb).1,by rw [←(hv a ha).2]; exact (hp a (hv a ha).1).1,
        by rw [←(hv b hb).2]; exact (hp b (hv b hb).1).1, hab,x,hx,y,hy,hxy,hax,hay,hbx,hby⟩
  have hw : W.card = 16 := by
    unfold W
    rw [card_biUnion (by intro X hX Y hY hne; exact hdis X hX Y hY hne)]
    calc
      _ = ∑ _X ∈ F, 4 := sum_congr rfl hs
      _ = 16 := by simp [hf]
  have hsub : W ⊆ F.biUnion K := fun a ha => mem_biUnion.mpr ⟨t a,ht a ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hn' := calc
    W.card ≤ (F.biUnion K).card := card_le_card hsub
    _ ≤ ∑ X ∈ F, (K X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ F, 3 := sum_le_sum hk
    _ = 12 := by simp [hf]
  omega

end ThreeRows
namespace FourRows
open Finset
def AP (A : Finset ℂ) : Prop :=
  ∃ z e : ℂ, ‖e‖ = 1 ∧ ∀ p ∈ A, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e

lemma AP.sub {A B : Finset ℂ} (h : AP A) (hsub : B ⊆ A) : AP B := by
  obtain ⟨z,e,he,hx⟩ := h
  exact ⟨z,e,he, fun p hp => hx p (hsub hp)⟩

lemma AP.row {A : Finset ℂ} (h : AP A) (h3 : A.card=3) : ThreeRows.Row A := by
  obtain ⟨z,e,he,hx⟩ := h
  refine ⟨BlueFour.gridOf he hx,h3,?_⟩
  let p (i : ℕ) := z+(i:ℂ)*e
  have aux {i j k : ℕ} (hi : p i ∈ A) (hj : p j ∈ A) (hk : p k ∈ A)
      (hij : i < j) (hjk : j < k) :
      ∃ x∈A, ∃ y∈A, x≠y ∧ ∀ u : ℂ, dist u x=1 → dist u y=1 → u∈A := by
    have distik : dist (p i) (p k) = (k:ℝ) - i := by
      rw [dist_comm, dist_eq_norm, show p k-p i=(((k:ℝ)-i:ℝ):ℂ)*e by unfold p; push_cast; ring,
        norm_mul,he,mul_one,Complex.norm_real,Real.norm_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast (show i ≤ k by omega))
    refine ⟨p i,hi,p k,hk,?_,?_⟩
    · exact dist_pos.mp (by rw [distik]; exact sub_pos.mpr (by exact_mod_cast hij.trans hjk))
    intro u hui huk
    have htri := dist_triangle (p i) u (p k)
    rw [distik,dist_comm (p i) u,hui,huk] at htri
    have hki : k ≤ i+2 := by exact_mod_cast (show (k:ℝ) ≤ (i:ℝ)+2 by linarith)
    have h2 : dist (p i) (p k) = 2 := by
      rw [distik,show k=i+2 by omega];push_cast;ring
    have hmid := ThreeRows.mid hui huk h2
    have hu : u = p j := by
      rw [show j=i+1 by omega]
      rw [show k=i+2 by omega] at hmid
      unfold p at hmid ⊢
      push_cast at hmid ⊢
      linear_combination hmid / 2
    exact hu.symm ▸ hj
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := card_eq_three.mp h3
  have ha : a ∈ A := by simp [heq]
  have hb : b ∈ A := by simp [heq]
  have hc : c ∈ A := by simp [heq]
  obtain ⟨i,_,ai⟩ := hx a ha
  obtain ⟨j,_,bj⟩ := hx b hb
  obtain ⟨k,_,ck⟩ := hx c hc
  have hij : i ≠ j := by intro h;apply hab;rw [ai,bj,h]
  have hik : i ≠ k := by intro h;apply hac;rw [ai,ck,h]
  have hjk : j ≠ k := by intro h;apply hbc;rw [bj,ck,h]
  have hi : p i ∈ A := by unfold p; rw [←ai]; exact ha
  have hj : p j ∈ A := by unfold p; rw [←bj]; exact hb
  have hk : p k ∈ A := by unfold p; rw [←ck]; exact hc
  rcases (show i < j ∧ j < k ∨ i < k ∧ k < j ∨ j < i ∧ i < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j ∨ k < j ∧ j < i by omega) with
    h|h|h|h|h|h
  · exact aux hi hj hk h.1 h.2
  · exact aux hi hk hj h.1 h.2
  · exact aux hj hi hk h.1 h.2
  · exact aux hj hk hi h.1 h.2
  · exact aux hk hi hj h.1 h.2
  · exact aux hk hj hi h.1 h.2

lemma threeAP {A B C : Finset ℂ} (ha : AP A) (hb : AP B) (hc : AP C)
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (hC : 3 ≤ C.card) : ThreeRows.Tri A B C := by
  obtain ⟨X,hx,hX⟩ := exists_subset_card_eq hA
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq hB
  obtain ⟨Z,hz,hZ⟩ := exists_subset_card_eq hC
  obtain ⟨a,h1,b,h2,c,h3,h⟩ := ThreeRows.transversal ((ha.sub hx).row hX)
    ((hb.sub hy).row hY) ((hc.sub hz).row hZ)
  exact ⟨a,hx h1,b,hy h2,c,hz h3,h⟩

def Good (F : Finset (Finset ℂ)) := ∃ R : Finset ℂ,
  (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R
lemma give {F : Finset (Finset ℂ)} {A B C D : Finset ℂ} {a b c d : ℂ}
    (hs : F ⊆ {A,B,C,D}) (ha : a∈A) (hb : b∈B) (hc : c∈C) (hd : d∈D)
    (ab : dist a b≠1) (ac : dist a c≠1) (ad : dist a d≠1)
    (bc : dist b c≠1) (bd : dist b d≠1) (cd : dist c d≠1) : Good F := by
  refine ⟨{a,b,c,d},?_,?_⟩
  · intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> first | assumption | (rwa [dist_comm]) | simp
  · intro X hX
    have h := hs hX
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨a,ha, by simp⟩
    · exact ⟨b,hb, by simp⟩
    · exact ⟨c,hc, by simp⟩
    · exact ⟨d,hd, by simp⟩

lemma pair {X Y : Finset ℂ} (hx : AP X) (hy : AP Y) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) :
    ∃ x∈X, ∃ y∈Y, dist x y≠1 := by
  obtain ⟨z,e,he,h⟩ := hx
  obtain ⟨w,f,hf,g⟩ := hy
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hX
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hY
  by_contra! hh
  have dd (a) (ha : a∈Y) (x) (hx : x∈X) : dist a x=1 := by rw [dist_comm]; exact hh x hx a ha
  exact hab (BlueFour.shared (BlueFour.gridOf he h) (BlueFour.gridOf hf g) hx hy hxy ha hb
    (dd a ha x hx) (dd a ha y hy) (dd b hb x hx) (dd b hb y hy))

lemma available {A : Finset ℂ} (ha : AP A) (hc : A.card = 4) (a : ℂ) :
    2 ≤ (A.filter (fun x => dist a x≠1)).card := by
  obtain ⟨z,e,he,h⟩ := ha
  have hh := BlueFour.hitsTwo he h a
  have ht := card_filter_add_card_filter_not (s:=A) (fun x => dist a x=1)
  change 2 ≤ (A.filter (fun x => ¬ dist a x=1)).card
  omega

lemma disj {F : Finset (Finset ℂ)} (hf : F.card=4) (hs : ∀ X∈F, X.card=4)
    (hg : ∀ X∈F, AP X) (hn : ¬Good F) :
    ∀ X∈F, ∀ Y∈F, X≠Y → Disjoint X Y := by
  intro A hA B hB hAB
  refine disjoint_left.mpr ?_
  intro a ha hb
  have hB' := mem_erase.mpr ⟨Ne.symm hAB,hB⟩
  have hh : ((F.erase A).erase B).card=2 := by rw [card_erase_of_mem hB',card_erase_of_mem hA,hf]
  obtain ⟨C,D,_,he⟩ := card_eq_two.mp hh
  have he' : F = {A,B,C,D} := by rw [←he,insert_erase hB',insert_erase hA]
  have hC : C∈F := by simp [he']
  have hD : D∈F := by simp [he']
  obtain ⟨c,hc,d,hd,hcd⟩ := pair ((hg C hC).sub (filter_subset _ _))
    ((hg D hD).sub (filter_subset _ _)) (available (hg C hC) (hs C hC) a) (available (hg D hD) (hs D hD) a)
  obtain ⟨hc,ac⟩ := mem_filter.mp hc
  obtain ⟨hd,ad⟩ := mem_filter.mp hd
  exact hn (give he'.le ha hb hc hd (by simp) ac ad ac ad hcd)

lemma blocked {F : Finset (Finset ℂ)} (hf : F.card=4) (hs : ∀ X∈F, X.card=4)
    (hg : ∀ X∈F, AP X) (hn : ¬Good F) :
    ∀ a∈F.biUnion id, ∃ X∈F, a∉X ∧ ∃ x∈X, ∃ y∈X, x≠y ∧ dist a x=1 ∧ dist a y=1 := by
  intro a ha
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp ha
  change a∈A at ha
  by_contra h
  have free (X) (hX : X∈F.erase A) : 3 ≤ (X.filter (fun x => dist a x ≠ 1)).card := by
    obtain ⟨hXA,hX⟩ := mem_erase.mp hX
    have hax : a∉X := fun hh => disjoint_left.mp (disj hf hs hg hn X hX A hA hXA) hh ha
    have hu : (X.filter (fun x => dist a x=1)).card ≤ 1 := by
      by_contra! ht
      obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ht
      obtain ⟨hx,h1⟩ := mem_filter.mp hx
      obtain ⟨hy,h2⟩ := mem_filter.mp hy
      exact h ⟨X,hX,hax,x,hx,y,hy,hxy,h1,h2⟩
    have ht := card_filter_add_card_filter_not (s:=X) (fun x => dist a x=1)
    have hc := hs X hX
    change 3 ≤ (X.filter (fun x => ¬dist a x=1)).card
    omega
  obtain ⟨B,C,D,_,_,_,he⟩ := card_eq_three.mp (show (F.erase A).card=3 by rw [card_erase_of_mem hA,hf])
  have hB : B∈F.erase A := by simp [he]
  have hC : C∈F.erase A := by simp [he]
  have hD : D∈F.erase A := by simp [he]
  have ha' (X) (hX : X∈F.erase A) := (hg X (mem_of_mem_erase hX)).sub (filter_subset (fun x => dist a x≠1) X)
  obtain ⟨b,hb,c,hc,d,hd,bc,bd,cd⟩ := threeAP (ha' B hB) (ha' C hC) (ha' D hD)
    (free B hB) (free C hC) (free D hD)
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨hc,ac⟩ := mem_filter.mp hc
  obtain ⟨hd,ad⟩ := mem_filter.mp hd
  exact hn (give (by rw [←he,insert_erase hA]) ha hb hc hd ab ac ad bc bd cd)

lemma full {F : Finset (Finset ℂ)} (hf : F.card=4) (hs : ∀ X∈F, X.card=4)
    (hg : ∀ X∈F, AP X) : Good F := by
  by_contra hn
  have hd := disj hf hs hg hn
  obtain ⟨X,hX,a,ha,b,hb,haX,hbX,hab,x,hx,y,hy,hxy,hax,hay,hbx,hby⟩ :=
    ThreeRows.mirrors hf hs hg hd (blocked hf hs hg hn)
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp ha
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hb
  change a∈A at ha
  change b∈B at hb
  obtain ⟨z,e,he,hgrid⟩ := hg X hX
  have gx := BlueFour.gridOf he hgrid
  have hab' := (BlueFour.centers gx hx hy hxy hax hay hbx hby).resolve_left hab
  have hBA : B ≠ A := by
    rintro rfl
    obtain ⟨u,v,hv,hh⟩ := hg B hB
    exact hab (BlueFour.shared gx (BlueFour.gridOf hv hh) hx hy hxy ha hb hax hay hbx hby)
  have hXA : X ≠ A := by rintro rfl;exact haX ha
  have hXB : X ≠ B := by rintro rfl;exact hbX hb
  have hB' := mem_erase.mpr ⟨hBA,hB⟩
  have hX' := mem_erase.mpr ⟨hXB,mem_erase.mpr ⟨hXA,hX⟩⟩
  have h1 : (((F.erase A).erase B).erase X).card=1 := by
    rw [card_erase_of_mem hX',card_erase_of_mem hB',card_erase_of_mem hA,hf]
  obtain ⟨D,hD⟩ := card_eq_one.mp h1
  have hD' : D ∈ ((F.erase A).erase B).erase X := by simp [hD]
  obtain ⟨_,hh⟩ := mem_erase.mp hD'
  obtain ⟨hDB,hh⟩ := mem_erase.mp hh
  obtain ⟨hDA,hDF⟩ := mem_erase.mp hh
  have haD : a∉D := fun h => disjoint_left.mp (hd D hDF A hA hDA) h ha
  have hbD : b∉D := fun h => disjoint_left.mp (hd D hDF B hB hDB) h hb
  obtain ⟨w,f,hf',hgrid'⟩ := hg D hDF
  obtain ⟨r,hr,d,hdd,ar,br,ad,bd,rd⟩ :=
    mirrorFinish he hf' hgrid hgrid' (hs X hX) (hs D hDF) haD hbD hx hy hxy hax hay hbx hby hab'
  exact hn (give (by rw [←hD,insert_erase hX',insert_erase hB',insert_erase hA]) ha hb hr hdd
    (by intro h;rw [h] at hab';norm_num at hab') ar ad br bd rd)

theorem transversal {F : Finset (Finset ℂ)} (hf : F.card≤4) (hs : ∀ X∈F, X.card=4)
    (hg : ∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) :
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R := by
  have aux (A B C : Finset ℂ) (ha : A∈F) (hb : B∈F) (hc : C∈F) (he : F⊆{A,B,C,C}) : Good F := by
    obtain ⟨a,h1,b,h2,c,h3,ab,ac,bc⟩ := threeAP (hg A ha) (hg B hb) (hg C hc)
      (by rw [hs A ha];decide) (by rw [hs B hb];decide) (by rw [hs C hc];decide)
    exact give he h1 h2 h3 h3 ab ac ac bc bc (by simp)
  have good : Good F := by
    rcases (show F.card=0 ∨ F.card=1 ∨ F.card=2 ∨ F.card=3 ∨ F.card=4 by omega) with h|h|h|h|h
    · exact ⟨∅,by simp, by simp [card_eq_zero.mp h]⟩
    · obtain ⟨A,he⟩ := card_eq_one.mp h
      exact aux A A A (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he])
    · obtain ⟨A,B,_,he⟩ := card_eq_two.mp h
      exact aux A B B (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he])
    · obtain ⟨A,B,C,_,_,_,he⟩ := card_eq_three.mp h
      exact aux A B C (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he])
    · exact full h hs hg
  obtain ⟨R,hi,hr⟩ := good
  refine ⟨R ∩ F.biUnion id,inter_subset_right,?_,?_⟩
  · exact fun x hx y hy => hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  intro X hX
  obtain ⟨r,hrX,hrR⟩ := hr X hX
  exact ⟨r,hrX,mem_inter.mpr ⟨hrR,mem_biUnion.mpr ⟨X,hX,hrX⟩⟩⟩

end FourRows
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
namespace BlueEleven
def triples : List (ℕ × ℕ × ℕ) := [(2,14,45),(3,36,105),(3,45,96),(4,60,117),(4,76,189),(2,44,45),(5,110,153),(10,105,1377),(5,140,297),(10,135,2673),(5,155,288),(5,75,648),(2,62,21),(6,234,429),(3,126,105),(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,15,81),(2,41,225),(1,39,0),(1,60,0),(1,63,0),(1,28,0),(1,49,0),(1,44,0),(1,51,0),(1,19,0),(1,40,0),(1,12,0),(1,33,0),(7,294,225)]
def vals : List ℤ := [1,4,7,9,12,16,19,25,28,36,39]
def pts : List (ℤ × ℤ) := [(420,529200),(-840,0),(210,661500),(-420,529200),(1470,661500),(2100,529200),(140,686000),(-280,627200),(2380,686000),(2800,627200),(525,429975),(105,694575),(-210,661500),(2835,429975),(3255,694575),(3570,661500),(588,359856),(84,698544),(-168,677376),(3612,359856),(4116,698544),(4368,677376),(630,308700),(70,700700),(-140,686000),(4410,308700),(4970,700700),(5180,686000),(660,270000),(5220,270000),(1260,529200),(1050,661500),(2310,661500),(2940,529200),(980,686000),(560,627200),(3220,686000),(3640,627200),(1365,429975),(945,694575),(630,661500),(3675,429975),(4095,694575),(4410,661500),(1428,359856),(924,698544),(672,677376),(4452,359856),(4956,698544),(5208,677376),(1470,308700),(910,700700),(700,686000),(5250,308700),(5810,700700),(6020,686000),(6720,0),(1890,661500),(3150,661500),(3780,529200),(1820,686000),(1400,627200),(4060,686000),(4480,627200),(2205,429975),(1785,694575),(4515,429975),(4935,694575),(5250,661500),(2268,359856),(1764,698544),(1512,677376),(5292,359856),(5796,698544),(6048,677376),(2730,661500),(3990,661500),(4620,529200),(2660,686000),(2240,627200),(4900,686000),(5320,627200),(3045,429975),(2625,694575),(5355,429975),(5775,694575),(6090,661500),(4830,661500),(5460,529200),(3500,686000),(3080,627200),(5740,686000),(6160,627200),(5670,661500),(6300,529200)]
def hit (p : ℤ × ℤ) (i : ℕ) : Bool :=
  [705600,2822400,4939200,6350400,8467200,11289600,13406400,17640000,19756800,25401600,27518400].contains ((p.1-840*(i:ℤ))^2+p.2)
def ok (p : ℤ × ℤ) : Bool :=
  decide (0 ≤ p.2) && ((List.range 8).all fun i => decide (0 < (p.1-840*(i:ℤ))^2+p.2))
def proj (i j : ℕ) (a b : ℤ) : ℤ × ℤ :=
  let k := (j:ℤ)-i
  let X := 840*(i:ℤ) + (420/k)*(a-b+k^2)
  (X, 705600*a - (X-840*(i:ℤ))^2)
def covers (p q : ℤ × ℤ) : Bool :=
  (List.range 8).all fun i => hit p i || hit q i
def leftHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[0]?.getD 0
def rightHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[1]?.getD 0
def exc (m r : ℤ) : Bool :=
  decide ((m ≤ 5292000 ∧ r ≤ (m-5292000)^2) ∨
    (45158400 < m ∧ r < (m-45158400)^2) ∨
    ((m-5292000)^2 ≤ r ∧ (m-45158400)^2 < r))
def good (p q : ℤ × ℤ) : Bool :=
  let m := (p.1-q.1)^2+p.2+q.2
  let r := 4*p.2*q.2
  exc m r || triples.any fun t =>
    decide (m * t.1 = 705600*(t.2.1:ℤ) ∧ r * (t.1:ℤ)^2 = 705600^2*(t.2.2:ℤ))
def om1 (i : ℕ) := if i = 0 then 1 else 0
def om2 (i : ℕ) := if i < 2 then 2 else 1
theorem scale : ((List.range 8).all fun i => (List.range 8).all fun j =>
    decide (i = j ∨ 420/((j:ℤ)-i)*((j:ℤ)-i) = 420)) = true := by decide +kernel
theorem single : ((List.range 8).all fun i => vals.all fun a => vals.all fun b =>
    let p := proj (om1 i) (om2 i) a b
    !(ok p && ((List.range 8).all fun j => decide (i=j) || hit p j)) ||
    decide ((p.1-840*(i:ℤ))^2 + p.2 = 2116800)) = true := by decide +kernel
theorem allpts : ((List.range 8).all fun i => (List.range 8).all fun j => vals.all fun b =>
    let p := proj i j 1 b
    decide (i=j) || !ok p || pts.contains p) = true := by decide +kernel
theorem holes : (pts.all fun p =>
    decide (leftHole p < 8 ∧ rightHole p < 8 ∧ leftHole p ≠ rightHole p) &&
    !hit p (leftHole p) && !hit p (rightHole p)) = true := by decide +kernel
def check (p : ℤ × ℤ) : Bool := vals.all fun a => vals.all fun b =>
    let q := proj (leftHole p) (rightHole p) a b
    !covers p q || !ok q || good p q
theorem table : (pts.all check) = true := by decide +kernel

def Bad (x y : ℝ) (i : ℕ) : Prop := ∃ a ∈ vals, (x-(i:ℝ))^2+y^2 = (a:ℝ)
theorem bad_of_mem (x y : ℝ) (i : ℕ)
    (h : (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) : Bad x y i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨1,by decide,by norm_num; exact h⟩
  · exact ⟨4,by decide,by norm_num; exact h⟩
  · exact ⟨7,by decide,by norm_num; exact h⟩
  · exact ⟨9,by decide,by norm_num; exact h⟩
  · exact ⟨12,by decide,by norm_num; exact h⟩
  · exact ⟨16,by decide,by norm_num; exact h⟩
  · exact ⟨19,by decide,by norm_num; exact h⟩
  · exact ⟨25,by decide,by norm_num; exact h⟩
  · exact ⟨28,by decide,by norm_num; exact h⟩
  · exact ⟨36,by decide,by norm_num; exact h⟩
  · exact ⟨39,by decide,by norm_num; exact h⟩

def Coord (x y : ℝ) (p : ℤ × ℤ) : Prop := (p.1:ℝ)=840*x ∧ (p.2:ℝ)=705600*y^2

theorem projected (x y : ℝ) (i j : ℕ) (hi : i < 8) (hj : j < 8) (hne : i ≠ j)
    (a b : ℤ) (ea : (x-(i:ℝ))^2+y^2 = (a:ℝ)) (eb : (x-(j:ℝ))^2+y^2 = (b:ℝ)) :
    Coord x y (proj i j a b) := by
  have h := scale
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have he := (h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).resolve_left hne
  let w : ℤ := 420/((j:ℤ)-i)
  have hw : (w:ℝ)*((j:ℝ)-i) = 420 := by
    change w*((j:ℤ)-i)=420 at he
    exact_mod_cast he
  let p := proj i j a b
  have hx : (p.1:ℝ)=840*x := by
    have hX : p.1=840*(i:ℤ) + w*(a-b+((j:ℤ)-i)^2) := rfl
    rw [hX]
    push_cast
    rw [show (a:ℝ)-b+((j:ℝ)-i)^2 = ((j:ℝ)-i)*(2*(x-i)) by linarith, ← mul_assoc, hw]
    ring
  refine ⟨hx,?_⟩
  change (p.2:ℝ)=705600*y^2
  have he' : p.2=705600*a-(p.1-840*(i:ℤ))^2 := rfl
  rw [he']
  push_cast
  rw [hx, ← ea]
  ring

theorem value (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p) (i : ℕ) :
    (((p.1-840*(i:ℤ))^2+p.2 : ℤ):ℝ) = 705600*((x-(i:ℝ))^2+y^2) := by
  push_cast
  rw [hc.1,hc.2]
  ring

theorem valid (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p)
    (h : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2) : ok p = true := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · have hh : (0:ℝ) ≤ p.2 := by rw [hc.2]; positivity
    exact_mod_cast hh
  intro i hi
  have hr : (0:ℝ) < (((p.1-840*(i:ℤ))^2+p.2 : ℤ):ℝ) := by
    rw [value x y p hc i]
    exact mul_pos (by norm_num) (h i (List.mem_range.mp hi))
  exact_mod_cast hr

theorem found (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p) (i : ℕ)
    (hi : Bad x y i) : hit p i = true := by
  obtain ⟨a,ha,ea⟩ := hi
  have hr := value x y p hc i
  rw [ea] at hr
  have he : (p.1-840*(i:ℤ))^2+p.2 = 705600*a := by exact_mod_cast hr
  unfold hit
  rw [he]
  simp [vals] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

theorem multi (x y u v : ℝ) (i : ℕ) (hi : i < 8) (he : (x-(i:ℝ))^2+y^2=1)
    (hu : ∀ j : ℕ, j < 8 → 0 < (u-(j:ℝ))^2+v^2)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h : ∀ j : ℕ, j < 8 → Bad x y j ∨ Bad u v j) :
    ∃ j : ℕ, j < 8 ∧ i ≠ j ∧ Bad x y j := by
  by_contra hn
  have hall : ∀ j : ℕ, j < 8 → i ≠ j → Bad u v j := by
    intro j hj hne
    exact (h j hj).resolve_left (fun hh => hn ⟨j,hj,hne,hh⟩)
  have ho : om1 i < 8 ∧ om2 i < 8 ∧ i ≠ om1 i ∧ i ≠ om2 i ∧ om1 i ≠ om2 i := by
    unfold om1 om2
    split_ifs <;> omega
  obtain ⟨h1,h2,h3,h4,h5⟩ := ho
  obtain ⟨a,ha,ea⟩ := hall _ h1 h3
  obtain ⟨b,hb,eb⟩ := hall _ h2 h4
  let p := proj (om1 i) (om2 i) a b
  have hc : Coord u v p := projected u v _ _ h1 h2 h5 a b ea eb
  have hp := valid u v p hc hu
  have hhit : ((List.range 8).all fun j => decide (i=j) || hit p j) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    rw [Bool.or_eq_true,decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun hne => found u v p hc j (hall j (List.mem_range.mp hj) hne)
  have H := single
  rw [List.all_eq_true] at H
  have H' := H i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at H'
  have H'' := H' a ha
  rw [List.all_eq_true] at H''
  have hs := H'' b hb
  change (!(ok p && ((List.range 8).all fun j => decide (i=j) || hit p j)) ||
    decide ((p.1-840*(i:ℤ))^2 + p.2 = 2116800)) = true at hs
  rw [hp,hhit] at hs
  have heq : (p.1-840*(i:ℤ))^2+p.2=2116800 := by simpa using hs
  have hq := value u v p hc i
  rw [heq] at hq
  norm_num at hq
  nlinarith only [he, hq, hd, sq_nonneg (2*(x-(i:ℝ)) + (u-(i:ℝ))), sq_nonneg (2*y+v)]

theorem candidates (x y u v : ℝ)
    (hx : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2)
    (hu : ∀ i : ℕ, i < 8 → 0 < (u-(i:ℝ))^2+v^2)
    (hunit : ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 = 1)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i) :
    ∃ p ∈ pts, Coord x y p ∧ ∃ a ∈ vals, ∃ b ∈ vals,
      Coord u v (proj (leftHole p) (rightHole p) a b) := by
  obtain ⟨i,hi,he⟩ := hunit
  obtain ⟨j,hj,hne,c,hc,ec⟩ := multi x y u v i hi he hu hd h
  let p := proj i j 1 c
  have hcp : Coord x y p := projected x y i j hi hj hne 1 c (by simpa using he) ec
  have hp := valid x y p hcp hx
  have hm : p ∈ pts := by
    have H := allpts
    simp only [List.all_eq_true] at H
    have h0 := H i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) c hc
    change (decide (i=j) || !ok p || pts.contains p) = true at h0
    simpa [hp,hne] using h0
  have ht := List.all_eq_true.mp holes p hm
  simp only [Bool.and_eq_true, decide_eq_true_eq,Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨hl,hr,hlr⟩,hfl⟩,hfr⟩ := ht
  obtain ⟨a,ha,ea⟩ := (h _ hl).resolve_left (fun ht => by
    have h1 := found x y p hcp _ ht; simp [hfl] at h1)
  obtain ⟨b,hb,eb⟩ := (h _ hr).resolve_left (fun ht => by
    have h1 := found x y p hcp _ ht; simp [hfr] at h1)
  exact ⟨p,hm,hcp,a,ha,b,hb,projected u v _ _ hl hr hlr a b ea eb⟩

theorem evaluate (x y u v : ℝ) (p q : ℤ × ℤ) (hp : Coord x y p) (hq : Coord u v q)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h64 : (x-u)^2+(y-v)^2 ≤ 64) (hg : good p q = true) :
    ∃ t ∈ triples, (((x-u)^2+(y-v)^2)*t.1 - t.2.1)^2 = (t.2.2 : ℝ) := by
  let M := (p.1-q.1)^2+p.2+q.2
  let R := 4*p.2*q.2
  let d := (x-u)^2+(y-v)^2
  let D := 705600*d
  have hsq : ((M:ℝ)-D)^2 = (R:ℝ) := by
    unfold M R D d
    push_cast
    rw [hp.1,hp.2,hq.1,hq.2]
    ring
  have hl : 5292000 < D := by unfold D d; linarith
  have hh : D ≤ 45158400 := by unfold D d; linarith
  change (exc M R || triples.any fun t =>
    decide (M * t.1 = 705600*(t.2.1:ℤ) ∧ R * (t.1:ℤ)^2 = 705600^2*(t.2.2:ℤ))) = true at hg
  rw [Bool.or_eq_true] at hg
  rcases hg with he|ht
  · unfold exc at he
    rw [decide_eq_true_eq] at he
    have H : ((M:ℝ) ≤ 5292000 ∧ (R:ℝ) ≤ ((M:ℝ)-5292000)^2) ∨
        (45158400 < (M:ℝ) ∧ (R:ℝ) < ((M:ℝ)-45158400)^2) ∨
        (((M:ℝ)-5292000)^2 ≤ (R:ℝ) ∧ ((M:ℝ)-45158400)^2 < (R:ℝ)) := by
      exact_mod_cast he
    exfalso
    rcases H with ⟨hm,hr⟩|⟨hm,hr⟩|⟨hr,hs⟩
    · nlinarith only [hr, hsq, mul_pos (sub_pos.mpr hl) (show 0 < D+5292000-2*(M:ℝ) by linarith)]
    · nlinarith only [hr,hsq,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*(M:ℝ)-45158400-D by linarith)]
    · by_cases hm : (M:ℝ) ≤ D
      · nlinarith only [hs,hsq,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 45158400+D-2*(M:ℝ) by linarith)]
      · nlinarith only [hr,hsq,mul_pos (sub_pos.mpr hl) (show 0 < 2*(M:ℝ)-D-5292000 by linarith)]
  · obtain ⟨t,ht,hval⟩ := List.any_eq_true.mp ht
    rw [decide_eq_true_eq] at hval
    have hm : (M:ℝ)*t.1 = 705600*(t.2.1:ℝ) := by exact_mod_cast hval.1
    have hr : (R:ℝ)*(t.1:ℝ)^2 = 705600^2*(t.2.2:ℝ) := by exact_mod_cast hval.2
    refine ⟨t,ht,?_⟩
    change (d*(t.1:ℝ)-(t.2.1:ℝ))^2 = (t.2.2:ℝ)
    have he : ((M:ℝ)-D)*(t.1:ℝ) = -705600*(d*(t.1:ℝ)-(t.2.1:ℝ)) := by
      unfold D
      linarith only [hm]
    have hv := congrArg (fun z : ℝ => z^2) he
    rw [mul_pow,hsq,hr] at hv
    linarith only [hv]

theorem classify
    (x y u v : ℝ) (hx : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2)
    (hu : ∀ i : ℕ, i < 8 → 0 < (u-(i:ℝ))^2+v^2)
    (hunit : ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 = 1)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h64 : (x-u)^2+(y-v)^2 ≤ 64)
    (hcover : ∀ i : ℕ, i < 8 → (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∨
      (u-(i:ℝ))^2+v^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    ∃ t ∈ triples, (((x-u)^2+(y-v)^2)*t.1 - t.2.1)^2 = (t.2.2 : ℝ) := by
  have h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i :=
    fun i hi => (hcover i hi).imp (bad_of_mem x y i) (bad_of_mem u v i)
  obtain ⟨p,hp,hcp,a,ha,b,hb,hcq⟩ := candidates x y u v hx hu hunit hd h
  let q := proj (leftHole p) (rightHole p) a b
  have hq := valid u v q hcq hu
  have hh : covers p q = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [Bool.or_eq_true]
    exact (h i (List.mem_range.mp hi)).imp (found x y p hcp i) (found u v q hcq i)
  have H := List.all_eq_true.mp table p hp
  unfold check at H
  simp only [List.all_eq_true] at H
  have HG := H a ha b hb
  change (!covers p q || !ok q || good p q) = true at HG
  exact evaluate x y u v p q hcp hcq hd h64 (by simpa [hh,hq] using HG)

end BlueEleven

theorem blue188_geom_third11 (z d a b : ℂ) (hd : ‖d‖=1)
    (ha : a ∉ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hb : b ∉ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hu : ∃ r ∈ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d), dist r a = 1 ∨ dist r b = 1)
    (lo : 15/2<dist b a ^ 2) (hi : dist b a ^ 2 ≤ 64)
    (he : ¬ ∃ t∈BlueEleven.triples, (dist b a ^ 2*t.1 - t.2.1)^2=(t.2.2:ℝ)) :
    ∃ c ∈ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d),
      dist b c ^ 2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
      dist a c ^ 2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  classical
  let F : Finset ℝ := {1,4,7,9,12,16,19,25,28,36,39}
  let p (i : ℕ) := z+(i:ℂ)*d
  let L := (Finset.range 8).image p
  let f := fun x : ℂ => (x-z)/d
  have hd' : d ≠ 0 := by intro he'; simp [he'] at hd
  have hdist : ∀ x y : ℂ, dist x y ^ 2 = ((f x).re-(f y).re)^2+((f x).im-(f y).im)^2 := by
    intro x y
    have e : dist x y = ‖f x - f y‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
    rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hline : ∀ x : ℂ, ∀ i : ℕ, dist x (p i) ^ 2 = ((f x).re-(i:ℝ))^2+(f x).im^2 := by
    intro x i
    have hval : f (p i) = (i:ℂ) := by
      unfold f p
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd']
    rw [hdist, hval]
    simp
  have hp : ∀ x : ℂ, x ∉ L → ∀ i : ℕ, i < 8 → 0 < ((f x).re-(i:ℝ))^2+(f x).im^2 := by
    intro x hx i hii
    rw [← hline]
    have hne : x ≠ p i := fun h => hx (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hii,h.symm⟩)
    exact pow_pos (dist_pos.mpr hne) 2
  obtain ⟨r,hr,hru⟩ := hu
  obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hr
  by_contra hn
  have hc : ∀ j : ℕ, j < 8 → dist b (p j) ^ 2 ∈ F ∨ dist a (p j) ^ 2 ∈ F := by
    intro j hj
    by_cases h : dist b (p j)^2 ∈ F
    · exact Or.inl h
    · exact Or.inr (by by_contra ht; exact hn ⟨p j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,h,ht⟩)
  have aux : ∀ x y : ℂ, x ∉ L → y ∉ L → dist (p i) x = 1 → dist x y = dist b a →
      (∀ j : ℕ, j < 8 → dist x (p j)^2 ∈ F ∨ dist y (p j)^2 ∈ F) → False := by
    intro x y hx hy hux hxy hc'
    have heq := (hdist x y).symm.trans (congrArg (fun t : ℝ => t^2) hxy)
    have hu' : ∃ j : ℕ, j < 8 ∧ ((f x).re-(j:ℝ))^2+(f x).im^2=1 := by
      refine ⟨i,Finset.mem_range.mp hii,?_⟩
      rw [← hline, dist_comm, hux,one_pow]
    apply he
    rw [← heq]
    exact BlueEleven.classify (f x).re (f x).im (f y).re (f y).im (hp x hx) (hp y hy)
      hu' (by rw [heq]; exact lo) (by rw [heq]; exact hi) (by
        intro j hj
        rw [← hline,← hline]
        exact hc' j hj)
  rcases hru with h|h
  · exact aux a b ha hb h (dist_comm a b) (fun j hj => (hc j hj).symm)
  · exact aux b a hb ha h rfl hc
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


theorem p188_seven_unconditional : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
    (∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
    F.card ≤ 7 → ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R := by
  exact SevenAlt.seven blue188_geom_third11 (@FourRows.transversal)
#print axioms p188_seven_unconditional
