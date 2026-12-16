import Blue4Combined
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
#print axioms transversal

end FourRows
