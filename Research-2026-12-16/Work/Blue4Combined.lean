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
