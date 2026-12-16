import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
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

lemma over {A B C : Finset ℂ} (hB : Row B) (hC : Row C) (hn : ¬Tri A B C)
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
    · exact (over hB hC hn ha).elim (fun h => .inl (.inr h)) Or.inr
    · exact (over hC hA hn' hb).elim Or.inr (fun h => .inl (.inl h))
    · exact .inl (over hA hB hn'' hc)
  have he : (A ∪ B ∪ C).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(separate hB hn'').symm,separate hA hn'⟩),
        card_union_of_disjoint (separate hC hn), hA.2.1,hB.2.1,hC.2.1]
  have hx : X.card ≤ 2 := bound hA hB hC hn
  have hy : Y.card ≤ 2 := bound hB hC hA hn'
  have hz : Z.card ≤ 2 := bound hC hA hB hn''
  have hle := (card_le_card hs).trans (card_union_le (X ∪ Y) Z)
  have hh := card_union_le X Y
  omega
#print axioms transversal
end ThreeRows


namespace ThreeRows
open Finset
lemma three_names {U : Finset (Finset ℂ)} (h : U.Nonempty) (hk : U.card ≤ 3) :
    ∃ A B C : Finset ℂ, U = {A,B,C} := by
  have hp := card_pos.mpr h
  interval_cases he : U.card
  · obtain ⟨a,rfl⟩ := card_eq_one.mp he
    exact ⟨a,a,a,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp he
    exact ⟨a,b,b,by simp⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp he
    exact ⟨a,b,c,rfl⟩

theorem extend {Q S : Finset ℂ} {F : Finset (Finset ℂ)}
    (hs : S ⊆ Q) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    (hf : ∀ B ∈ F, B ⊆ Q)
    (hk : (F.filter (fun B => Disjoint B S)).card ≤ 3)
    (hw : ∀ B ∈ F, Disjoint B S →
      ∃ W : Finset ℂ, Row W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) ∧ ∀ B ∈ F, ∃ r ∈ B, r ∈ R := by
  classical
  let U := F.filter (fun B => Disjoint B S)
  have hx : ∀ B ∈ F, B ∉ U → ∃ r ∈ B, r ∈ S := by
    intro B hb he
    exact not_disjoint_iff.mp fun hd => he (mem_filter.mpr ⟨hb,hd⟩)
  by_cases h : U.Nonempty
  · obtain ⟨A,B,C,hu⟩ := three_names h hk
    have hA : A ∈ U := by rw [hu]; simp
    have hB : B ∈ U := by rw [hu]; simp
    have hC : C ∈ U := by rw [hu]; simp
    obtain ⟨X,hX,xA,xS⟩ := hw A (mem_filter.mp hA).1 (mem_filter.mp hA).2
    obtain ⟨Y,hY,yB,yS⟩ := hw B (mem_filter.mp hB).1 (mem_filter.mp hB).2
    obtain ⟨Z,hZ,zC,zS⟩ := hw C (mem_filter.mp hC).1 (mem_filter.mp hC).2
    obtain ⟨x,hx',y,hy',z,hz',hxy,hxz,hyz⟩ := transversal hX hY hZ
    have xx := xA hx'
    have yy := yB hy'
    have zz := zC hz'
    have addOne : ∀ D : Finset ℂ, (∀ a ∈ D, ∀ b ∈ D, dist a b ≠ 1) →
        ∀ t : ℂ, (∀ b ∈ D, dist t b ≠ 1) → ∀ a ∈ insert t D, ∀ b ∈ insert t D, dist a b ≠ 1 := by
      intro D hd t ht a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · simp
      · exact ht _ hb'
      · rw [dist_comm]; exact ht _ ha'
      · exact hd _ ha' _ hb'
    refine ⟨insert x (insert y (insert z S)), insert_subset (hf A (mem_filter.mp hA).1 xx)
      (insert_subset (hf B (mem_filter.mp hB).1 yy) (insert_subset (hf C (mem_filter.mp hC).1 zz) hs)), ?_, ?_⟩
    · have iz := addOne S hi z (zS z hz')
      have iy := addOne _ iz y (by
        intro s hm
        rcases mem_insert.mp hm with rfl|hm'
        · exact hyz
        · exact yS y hy' _ hm')
      apply addOne _ iy
      intro s hm
      simp only [mem_insert] at hm
      rcases hm with rfl|rfl|hm'
      · exact hxy
      · exact hxz
      · exact xS x hx' _ hm'
    · intro E he
      by_cases hm : E ∈ U
      · rw [hu] at hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl
        · exact ⟨x,xx,by simp⟩
        · exact ⟨y,yy,by simp⟩
        · exact ⟨z,zz,by simp⟩
      · obtain ⟨r,hr,hr'⟩ := hx E he hm
        exact ⟨r,hr,mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hr'))⟩
  · exact ⟨S,hs,hi,fun B hb => hx B hb (fun hm => h ⟨B,hm⟩)⟩
#print axioms extend
end ThreeRows

