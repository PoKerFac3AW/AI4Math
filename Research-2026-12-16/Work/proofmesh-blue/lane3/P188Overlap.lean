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
namespace EightInter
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



theorem blue188_bound10 (z d a b : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    :
    5 ≤ ((Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b} : Finset ℂ),
      dist s (z+(i:ℂ)*d) ≠ 1)).card := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  let S : Finset ℂ := {a,b}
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
  have hu := pair_small a ha b hb dab
  let T := (Finset.range 8).filter (fun i => ∀ s ∈ S, dist s (p i) ≠ 1)
  have hall : Finset.range 8 ⊆ B a ∪ B b ∪ T := by
    intro i hi
    by_cases h : ∀ s ∈ S, dist s (p i) ≠ 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨s,hs,he⟩ := h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    apply Finset.mem_union_left
    rcases hs with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩)
  have hm := (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hm
  change 5 ≤ T.card
  omega
def Five (X : Finset ℂ) :=
  X.card = 5 ∧ ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d
theorem available (a b : ℂ) (B : Finset ℂ)
    (hline : ∃ z d : ℂ, ‖d‖=1 ∧ B=(Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hdis : Disjoint B ({a,b} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    :
    ∃ W : Finset ℂ, Five W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ ({a,b} : Finset ℂ), dist w s ≠ 1 := by
  classical
  obtain ⟨z,d,hd,rfl⟩ := hline
  have hn : ∀ i : ℕ, i < 8 → z+(i:ℂ)*d ∉ ({a,b} : Finset ℂ) := by
    intro i hi hmem
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hmem
  let U := (Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b} : Finset ℂ), dist s (z+(i:ℂ)*d) ≠ 1)
  have hc : 5≤U.card := blue188_bound10 z d a b hd hn dab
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

theorem extend (five : ∀ {F : Finset (Finset ℂ)}, F.card ≤ 5 → (∀ X∈F, X.card=5) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R) {Q S : Finset ℂ} {F : Finset (Finset ℂ)}
    (hs : S ⊆ Q) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    (hf : ∀ B ∈ F, B ⊆ Q)
    (hk : (F.filter (fun B => Disjoint B S)).card ≤ 5)
    (hw : ∀ B ∈ F, Disjoint B S →
      ∃ W : Finset ℂ, Five W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) ∧ ∀ B ∈ F, ∃ r ∈ B, r ∈ R := by
  classical
  let U := F.filter (fun B => Disjoint B S)
  have hw' : ∀ B∈U, ∃ W : Finset ℂ, Five W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1 :=
    fun B hb => hw B (mem_filter.mp hb).1 (mem_filter.mp hb).2
  choose! f hx hsub hfree using hw'
  have hh : ∀ X∈U.image f, Five X := by
    intro X hX
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hX
    exact hx B hb
  obtain ⟨R,hr,hrind,hrhit⟩ := five (F:=U.image f) (card_image_le.trans hk) (fun X hm => (hh X hm).1)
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

def D : List ℤ := [1,4,7,9,12,16,19,25,28,36,39]
theorem calc8 : (D.all fun x => D.all fun y => (List.range 8).any (fun i =>
    decide (x + (i:ℤ)*(y-x-1) + (i:ℤ)^2 ∉ D))) = true := by decide +kernel
lemma pick (z d a : ℂ) (hd : ‖d‖=1) :
    ∃ b ∈ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d),
      dist a b ≠ 1 ∧ dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  let p (i : ℕ) := z+(i:ℂ)*d
  by_contra! hn
  have all (i : ℕ) (hi : i<8) : ∃ x∈D, dist a (p i)^2 = (x:ℝ) := by
    have h := hn (p i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    by_cases e : dist a (p i)=1
    · exact ⟨1,by decide,by simp [e]⟩
    specialize h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h|h|h|h|h|h|h|h|h
    · exact ⟨4,by decide,by simpa using h⟩
    · exact ⟨7,by decide,by simpa using h⟩
    · exact ⟨9,by decide,by simpa using h⟩
    · exact ⟨12,by decide,by simpa using h⟩
    · exact ⟨16,by decide,by simpa using h⟩
    · exact ⟨19,by decide,by simpa using h⟩
    · exact ⟨25,by decide,by simpa using h⟩
    · exact ⟨28,by decide,by simpa using h⟩
    · exact ⟨36,by decide,by simpa using h⟩
    · exact ⟨39,by decide,by simpa using h⟩
  obtain ⟨x,hx,ex⟩ := all 0 (by decide)
  obtain ⟨y,hy,ey⟩ := all 1 (by decide)
  obtain ⟨i,hi,hnot⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp calc8 x hx) y hy)
  obtain ⟨u,hu,eu⟩ := all i (List.mem_range.mp hi)
  have eq : x+(i:ℤ)*(y-x-1)+(i:ℤ)^2=u := by
    have hd' : ‖d‖^2=1 := by rw [hd]; norm_num
    have he : (x:ℝ)+(i:ℝ)*((y:ℝ)-x-1)+(i:ℝ)^2 = (u:ℝ) := by
      rw [←ex,←ey,←eu]
      unfold p
      simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im] at hd' ⊢
      push_cast
      linear_combination ((i:ℝ)-(i:ℝ)^2) * hd'
    exact_mod_cast he
  exact of_decide_eq_true hnot (eq.symm ▸ hu)

theorem overlap (five : ∀ {F : Finset (Finset ℂ)}, F.card ≤ 5 → (∀ X∈F, X.card=5) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R)
    (Q : Finset ℂ) (F : Finset (Finset ℂ))
    (hF : ∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hs : F.card ≤ 8) (ho : ∃ A∈F, ∃ B∈F, A≠B ∧ ∃ a∈A, a∈B) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R := by
  classical
  obtain ⟨A,hA,B,hB,hne,a,ha,hb⟩ := ho
  have hq := (hF A hA).1 ha
  by_cases hh : ∀ C∈F, a∈C
  · exact ⟨{a},singleton_subset_iff.mpr hq,by simp,fun C hC => ⟨a,hh C hC,by simp⟩⟩
  push Not at hh
  obtain ⟨C,hC,hac⟩ := hh
  obtain ⟨z,d,hd,he⟩ := (hF C hC).2
  obtain ⟨b,hbc,he',hdab⟩ := pick z d a hd
  rw [←he] at hbc
  let S : Finset ℂ := {a,b}
  have hsub : S ⊆ Q := insert_subset hq (singleton_subset_iff.mpr ((hF C hC).1 hbc))
  have hgood : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1 := by
    simp [S,he',dist_comm b a]
  have hm : (F.filter (fun B => Disjoint B S)).card ≤ 5 := by
    have hA' : A∈F.erase B := mem_erase.mpr ⟨hne,hA⟩
    have hC' : C∈(F.erase B).erase A := mem_erase.mpr ⟨fun h => hac (h.symm ▸ ha),
      mem_erase.mpr ⟨fun h => hac (h.symm ▸ hb),hC⟩⟩
    have hu : F.filter (fun B => Disjoint B S) ⊆ ((F.erase B).erase A).erase C := by
      intro Y hY
      obtain ⟨hy,hdis⟩ := mem_filter.mp hY
      have hno := Finset.disjoint_left.mp hdis
      exact mem_erase.mpr ⟨fun h => hno (h.symm ▸ hbc) (by simp [S]),
        mem_erase.mpr ⟨fun h => hno (h.symm ▸ ha) (by simp [S]),
        mem_erase.mpr ⟨fun h => hno (h.symm ▸ hb) (by simp [S]),hy⟩⟩⟩
    have ht := card_le_card hu
    rw [card_erase_of_mem hC',card_erase_of_mem hA',card_erase_of_mem hB] at ht
    omega
  obtain ⟨R,hr,hi,hh⟩ := extend five hsub hgood (F:=F) (fun Y hY => (hF Y hY).1) hm
    (fun Y hY hd' => available a b Y (hF Y hY).2 hd' hdab)
  exact ⟨R,hr,fun x hx y hy _ => hi x hx y hy,hh⟩
#print axioms overlap
end EightInter

