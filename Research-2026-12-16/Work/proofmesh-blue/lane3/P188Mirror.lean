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

end ThreeRows
namespace ThreeRows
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
#print axioms mirrors
end ThreeRows

