import Blue4Outer
namespace FiveRows
open Finset FourRows ThreeRows

lemma remain {X : Finset ℂ} {a b : ℂ} (hx : X.card=3)
    (ha : (X.filter (fun x => dist a x=1)).card ≤ 1)
    (hb : (X.filter (fun x => dist b x=1)).card ≤ 1) :
    ∃ x∈X, dist a x≠1 ∧ dist b x≠1 := by
  by_contra h
  have hs : X ⊆ X.filter (fun x => dist a x=1) ∪ X.filter (fun x => dist b x=1) := by
    intro x hx'
    by_cases hh : dist a x=1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx',hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx',Classical.byContradiction fun hb' => h ⟨x,hx',hh,hb'⟩⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  omega

lemma mixed {D E X : Finset ℂ} (hD : AP D) (hd : 2 ≤ D.card)
    (hE : Row E) (hX : Row X) (hde : Disjoint D E) (hxe : Disjoint X E)
    (thin : ∀ d∈D, (X.filter (fun x => dist d x=1)).card ≤ 1) :
    Tri D E X := by
  classical
  by_contra hn
  obtain ⟨d,hd,e,he,hne⟩ := one_lt_card.mp hd
  obtain ⟨x,hx,y,hy,hxy,forbid⟩ := hE.2.2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (E \ {x,y}).card by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩),hE.2.1,
      card_insert_of_notMem (by simp [hxy]),card_singleton];decide)
  obtain ⟨hz,hout⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hout
  have hfill : E={x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩
    · rw [hE.2.1,card_insert_of_notMem (by simp [hxy,Ne.symm hout.1]),
        card_insert_of_notMem (by simp [Ne.symm hout.2]),card_singleton]
  have two (a : ℂ) (ha : a∈D) : dist a z=1 ∧ (dist a x=1 ∨ dist a y=1) := by
    have h2 : 1 < (E.filter (fun t => dist a t=1)).card := by
      rcases doubleCover hE hX hn ha with hh|hh
      · exact (mem_filter.mp hh).2
      · exact False.elim ((thin a ha).not_gt (mem_filter.mp hh).2)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h2
    obtain ⟨hi,hai⟩ := mem_filter.mp hi
    obtain ⟨hj,haj⟩ := mem_filter.mp hj
    have hab : dist a x=1 → dist a y=1 → False := fun h1 h2 =>
      disjoint_left.mp hde ha (forbid a h1 h2)
    rw [hfill] at hi hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | exact False.elim (hij rfl) | tauto
  obtain ⟨t,ht,hdt,het⟩ := remain hX.2.1 (thin d hd) (thin e he)
  have force (u : ℂ) (hu : u ∈ E) (huz : u ≠ z) : dist t u = 1 := by
    rw [dist_comm]
    by_contra h
    have aux (a) (ha : a∈D) (hat : dist a t≠1) : dist a u=1 :=
      Classical.byContradiction fun h' => hn ⟨a,ha,u,hu,t,ht,h',hat,h⟩
    obtain ⟨w,f,hf,hg⟩ := hD
    exact hne (shared hE.1 (BlueFour.gridOf hf hg) hu hz huz hd he (aux d hd hdt) (two d hd).1
      (aux e he het) (two e he).1)
  exact disjoint_left.mp hxe ht (forbid t (force x hx (Ne.symm hout.1)) (force y hy (Ne.symm hout.2)))

noncomputable def avail (D : Finset ℂ) (a b : ℂ) : Finset ℂ :=
  D.filter (fun p => dist a p ≠ 1 ∧ dist b p ≠ 1)

lemma lower {D : Finset ℂ} {a b : ℂ} (hf' : AP D) (hD : D.card=5) (ha : a∉D) (hb : b∉D)
    (hab : dist a b ^ 2 = 3) : 2 ≤ (avail D a b).card := by
  classical
  obtain ⟨w,f,hf,hd⟩ := hf'
  have h := fourBlock hf hd ha hb hab
  have he := card_filter_add_card_filter_not (s:=D) (fun p => dist a p=1 ∨ dist b p=1)
  have hh : avail D a b = D.filter fun p => ¬ (dist a p=1 ∨ dist b p=1) := by
    ext t; simp [avail,not_or]
  rw [hh]
  omega

lemma thin {X D : Finset ℂ} {a b x y : ℂ} (he' : AP X) (hf' : AP D)
    (hD : D.card=5) (ha : a∉D) (hb : b∉D) (xX : x∈X) (yX : y∈X)
    (hxy : x≠y) (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1)
    (hby' : dist b y=1) (hab : dist a b ^ 2=3) (h2 : (avail D a b).card=2) :
    ∀ d ∈ avail D a b, ((X \ {x,y}).filter (fun r => dist d r=1)).card ≤ 1 := by
  classical
  intro d hd'
  obtain ⟨dD,had,hbd⟩ := mem_filter.mp hd'
  obtain ⟨z,e,he,hx⟩ := he'
  obtain ⟨w,f,hf,hd⟩ := hf'
  by_contra! hh
  obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp hh
  obtain ⟨hr,hdr⟩ := mem_filter.mp hr
  obtain ⟨hs,hds⟩ := mem_filter.mp hs
  have rX := (mem_sdiff.mp hr).1
  have sX := (mem_sdiff.mp hs).1
  let hit (U : Finset ℂ) (c : ℂ) := U.filter (fun t => dist c t = 1)
  let G := hit D a ∪ hit D b
  have h3 : 3 ≤ G.card := by
    have eq : G = D.filter (fun p => dist a p = 1 ∨ dist b p = 1) := by
      ext t; simp only [G,hit,mem_union,mem_filter]; tauto
    rw [eq]
    have hh' : avail D a b = D.filter fun p => ¬ (dist a p=1 ∨ dist b p=1) := by
      ext t; simp [avail,not_or]
    rw [hh'] at h2
    have hh'' := card_filter_add_card_filter_not (s:=D) (fun p => dist a p=1 ∨ dist b p=1)
    omega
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


lemma triFive {D E X : Finset ℂ} (hD : AP D) (hE : AP E) (hX : Row X)
    (hd : 2 ≤ D.card) (he : 2 ≤ E.card)
    (hde : Disjoint D E) (hxe : Disjoint X E) (hxd : Disjoint X D)
    (td : D.card=2 → ∀ d∈D, (X.filter (fun x => dist d x=1)).card ≤ 1)
    (te : E.card=2 → ∀ e∈E, (X.filter (fun x => dist e x=1)).card ≤ 1) :
    Tri D E X := by
  by_cases d2 : D.card=2
  · by_cases e2 : E.card=2
    · obtain ⟨d,hd,e,he,hde⟩ := pair hD hE hd he
      obtain ⟨x,hx,dx,ex⟩ := remain hX.2.1 (td d2 d hd) (te e2 e he)
      exact ⟨d,hd,e,he,x,hx,hde,dx,ex⟩
    obtain ⟨C,hc,hC⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    obtain ⟨d,h1,c,h2,x,h3,hh⟩ := mixed hD hd ((hE.sub hc).row hC) hX
      (Disjoint.mono_right hc hde) (Disjoint.mono_right hc hxe) (td d2)
    exact ⟨d,h1,c,hc h2,x,h3,hh⟩
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
  by_cases e2 : E.card=2
  · obtain ⟨e,h1,b,h2,x,h3,eb,ex,bx⟩ := mixed hE he ((hD.sub hb).row hB) hX
      (Disjoint.mono_right hb hde.symm) (Disjoint.mono_right hb hxd) (te e2)
    exact ⟨b,hb h2,e,h1,x,h3,by rwa [dist_comm],bx,ex⟩
  obtain ⟨C,hc,hC⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
  obtain ⟨b,h1,c,h2,x,h3,hh⟩ := ThreeRows.transversal ((hD.sub hb).row hB) ((hE.sub hc).row hC) hX
  exact ⟨b,hb h1,c,hc h2,x,h3,hh⟩

lemma pick {F : Finset (Finset ℂ)} {a : ℂ}
    (hf : F.card ≤ 4) (hs : ∀ X∈F, 4 ≤ X.card) (hg : ∀ X∈F, AP X) (hfree : ∀ X∈F, ∀ x∈X, dist a x ≠ 1) :
    ∃ R : Finset ℂ, (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ (∀ X∈F, ∃ r∈X, r∈R) ∧ ∀ y∈R, dist a y≠1 := by
  classical
  choose! G g1 g2 using fun X hX => exists_subset_card_eq (hs X hX)
  have hcard : (F.image G).card ≤ 4 := card_image_le.trans hf
  have hsize : ∀ X∈F.image G, X.card=4 := by rintro _ h;obtain ⟨X,hX,rfl⟩ := mem_image.mp h;exact g2 X hX
  have hAP : ∀ X∈F.image G, AP X := by
    rintro _ h;obtain ⟨X,hX,rfl⟩ := mem_image.mp h;exact (hg X hX).sub (g1 X hX)
  obtain ⟨R,hR,hi,hh⟩ := FourRows.transversal hcard hsize hAP
  refine ⟨R,hi,?_,?_⟩
  · intro X hX
    obtain ⟨r,hr,hrr⟩ := hh (G X) (mem_image_of_mem G hX)
    exact ⟨r,g1 X hX hr,hrr⟩
  · intro y hy
    obtain ⟨Y,hY,hyy⟩ := mem_biUnion.mp (hR hy)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    exact hfree X hX y (g1 X hX hyy)

lemma give5 {F : Finset (Finset ℂ)} {A B D E X : Finset ℂ} {a b : ℂ}
    (hf : F = {A,B,D,E,X}) (ha : a∈A) (hb : b∈B) (hab : dist a b≠1)
    (ht : Tri (avail D a b) (avail E a b) (avail X a b)) : Good F := by
  obtain ⟨d,hd,e,he,x,hx,de,dx,ex⟩ := ht
  obtain ⟨hd,ad,bd⟩ := mem_filter.mp hd
  obtain ⟨he,ae,be⟩ := mem_filter.mp he
  obtain ⟨hx,ax,bx⟩ := mem_filter.mp hx
  refine ⟨{a,b,d,e,x},?_,?_⟩
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | (rwa [dist_comm]) | simp
  · intro Y hY
    rw [hf] at hY
    simp only [mem_insert,mem_singleton] at hY
    rcases hY with rfl|rfl|rfl|rfl|rfl
    · exact ⟨a,ha,by simp⟩
    · exact ⟨b,hb,by simp⟩
    · exact ⟨d,hd,by simp⟩
    · exact ⟨e,he,by simp⟩
    · exact ⟨x,hx,by simp⟩

lemma disjoint5 {F : Finset (Finset ℂ)} (hf : F.card=5) (hs : ∀ X∈F, X.card=5)
    (hg : ∀ X∈F, AP X) (hn : ¬Good F) : ∀ X∈F, ∀ Y∈F, X≠Y → Disjoint X Y := by
  intro A hA B hB hAB
  refine disjoint_left.mpr ?_
  intro a ha hb
  have hB' := mem_erase.mpr ⟨Ne.symm hAB,hB⟩
  have hh : ((F.erase A).erase B).card=3 := by rw [card_erase_of_mem hB',card_erase_of_mem hA,hf]
  obtain ⟨D,E,X,_,_,_,he⟩ := card_eq_three.mp hh
  have he' : F = {A,B,D,E,X} := by rw [←he,insert_erase hB',insert_erase hA]
  have hD : D∈F := by simp [he']
  have hE : E∈F := by simp [he']
  have hX : X∈F := by simp [he']
  have size (Y) (hY : Y∈F) : 3 ≤ (avail Y a a).card := by
    have hh := hs Y hY
    obtain ⟨z,d,hd,hy⟩ := hg Y hY
    have ht := BlueFour.hitsTwo hd hy a
    have hc := card_filter_add_card_filter_not (s:=Y) (fun x => dist a x=1)
    have heq : avail Y a a = Y.filter (fun x => ¬dist a x=1) := by ext; simp [avail]
    rw [heq];omega
  exact hn (give5 he' ha hb (by simp) (threeAP ((hg D hD).sub (filter_subset _ _))
    ((hg E hE).sub (filter_subset _ _)) ((hg X hX).sub (filter_subset _ _))
    (size D hD) (size E hE) (size X hX)))

lemma blocked5 {F : Finset (Finset ℂ)} (hf : F.card=5) (hs : ∀ X∈F, X.card=5)
    (hg : ∀ X∈F, AP X) (hn : ¬Good F) :
    ∀ a∈F.biUnion id, ∃ X∈F, a∉X ∧ ∃ x∈X, ∃ y∈X, x≠y ∧ dist a x=1 ∧ dist a y=1 := by
  intro a ha
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp ha
  change a∈A at ha
  by_contra h
  let G (X : Finset ℂ) := X.filter (fun x => ¬dist a x=1)
  have free (X) (hX : X∈F.erase A) : 4 ≤ (G X).card := by
    obtain ⟨hXA,hX⟩ := mem_erase.mp hX
    have hax : a∉X := fun hh => disjoint_left.mp (disjoint5 hf hs hg hn X hX A hA hXA) hh ha
    have hu : (X.filter (fun x => dist a x=1)).card ≤ 1 := by
      by_contra! ht
      obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ht
      obtain ⟨hx,h1⟩ := mem_filter.mp hx
      obtain ⟨hy,h2⟩ := mem_filter.mp hy
      exact h ⟨X,hX,hax,x,hx,y,hy,hxy,h1,h2⟩
    have ht := card_filter_add_card_filter_not (s:=X) (fun x => dist a x=1)
    have hc := hs X hX
    unfold G;omega
  have hh : ((F.erase A).image G).card ≤ 4 := card_image_le.trans (by rw [card_erase_of_mem hA,hf])
  obtain ⟨R,hi,hr,hr'⟩ := pick (a:=a) hh
    (by intro Y hY; obtain ⟨X,hX,rfl⟩ := mem_image.mp hY;exact free X hX)
    (by intro Y hY; obtain ⟨X,hX,rfl⟩ := mem_image.mp hY;exact (hg X (mem_of_mem_erase hX)).sub (filter_subset _ _))
    (by intro Y hY; obtain ⟨X,hX,rfl⟩ := mem_image.mp hY;exact fun x hx => (mem_filter.mp hx).2)
  apply hn
  refine ⟨insert a R,?_,?_⟩
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx2 <;> rcases mem_insert.mp hy with rfl|hy2
    · simp
    · exact hr' _ hy2
    · rw [dist_comm]; exact hr' _ hx2
    · exact hi x hx2 y hy2
  intro Y hY
  by_cases he : Y=A
  · exact ⟨a,he.symm ▸ ha,mem_insert_self _ _⟩
  obtain ⟨x,hx,hxx⟩ := hr _ (mem_image_of_mem G (mem_erase.mpr ⟨he,hY⟩))
  exact ⟨x,(mem_filter.mp hx).1,mem_insert_of_mem hxx⟩

lemma mirrorCount5 {W X : Finset ℂ} (hX : X.card = 5)
    (hg : ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d)
    (h : ∀ a∈W, a∉X ∧ ∃ x∈X, ∃ y∈X, x≠y ∧ dist a x=1 ∧ dist a y=1)
    (hn : ∀ a∈W, ∀ b∈W, a≠b → ∀ x∈X, ∀ y∈X, x≠y →
      dist a x=1 → dist a y=1 → dist b x=1 → dist b y=1 → False) : W.card ≤ 4 := by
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
theorem mirrors5 {F : Finset (Finset ℂ)} (hf : F.card=5) (hs : ∀ X∈F, X.card=5)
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
  have hk (X : Finset ℂ) (hX : X∈F) : (K X).card ≤ 4 := by
    have hv (a : ℂ) (ha : a∈K X) := mem_filter.mp ha
    apply mirrorCount5 (hs X hX) (hg X hX)
    · intro a ha; rw [←(hv a ha).2]; exact hp a (hv a ha).1
    · intro a ha b hb hab x hx y hy hxy hax hay hbx hby
      exact hn ⟨X,hX,a,(hv a ha).1,b,(hv b hb).1,by rw [←(hv a ha).2]; exact (hp a (hv a ha).1).1,
        by rw [←(hv b hb).2]; exact (hp b (hv b hb).1).1, hab,x,hx,y,hy,hxy,hax,hay,hbx,hby⟩
  have hw : W.card = 25 := by
    unfold W
    rw [card_biUnion (by intro X hX Y hY hne; exact hdis X hX Y hY hne)]
    calc
      _ = ∑ _X ∈ F, 5 := sum_congr rfl hs
      _ = 25 := by simp [hf]
  have hsub : W ⊆ F.biUnion K := fun a ha => mem_biUnion.mpr ⟨t a,ht a ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hn' := calc
    W.card ≤ (F.biUnion K).card := card_le_card hsub
    _ ≤ ∑ X ∈ F, (K X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ F, 4 := sum_le_sum hk
    _ = 20 := by simp [hf]
  omega



theorem full5 {F : Finset (Finset ℂ)} (hf : F.card=5) (hs : ∀ X∈F, X.card=5)
    (hg : ∀ X∈F, AP X) : Good F := by
  by_contra hn
  have hd := disjoint5 hf hs hg hn
  obtain ⟨X,hX,a,ha,b,hb,haX,hbX,hab,x,hx,y,hy,hxy,hax,hay,hbx,hby⟩ :=
    mirrors5 hf hs hg hd (blocked5 hf hs hg hn)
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
  have h1 : (((F.erase A).erase B).erase X).card=2 := by
    rw [card_erase_of_mem hX',card_erase_of_mem hB',card_erase_of_mem hA,hf]
  obtain ⟨D,E,hDE,hrem⟩ := card_eq_two.mp h1
  have hrest (Y : Finset ℂ) (hY : Y ∈ ((F.erase A).erase B).erase X) :
      Y∈F ∧ Disjoint X Y ∧ a∉Y ∧ b∉Y := by
    obtain ⟨hYX,hh⟩ := mem_erase.mp hY
    obtain ⟨hYB,hh⟩ := mem_erase.mp hh
    obtain ⟨hYA,hYF⟩ := mem_erase.mp hh
    exact ⟨hYF,hd X hX Y hYF (Ne.symm hYX),
      fun h => disjoint_left.mp (hd Y hYF A hA hYA) h ha,
      fun h => disjoint_left.mp (hd Y hYF B hB hYB) h hb⟩
  obtain ⟨hD,hXD,haD,hbD⟩ := hrest D (by simp [hrem])
  obtain ⟨hE,hXE,haE,hbE⟩ := hrest E (by simp [hrem])
  have hsX : (X \ {x,y}).card=3 := by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩),
      hs X hX,card_insert_of_notMem (by simp [hxy]),card_singleton]
  have heq : avail X a b = X \ {x,y} := by
    have pair (c : ℂ) (hc : dist c x=1) (hc' : dist c y=1) :
        X.filter (fun p => dist c p=1) = {x,y} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hx,hc⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hc'⟩)⟩
      · rw [card_insert_of_notMem (by simp [hxy]),card_singleton]
        exact BlueFour.hitsTwo he hgrid c
    ext t
    simp only [avail,mem_filter,mem_sdiff]
    have p := Finset.ext_iff.mp (pair a hax hay) t
    have q := Finset.ext_iff.mp (pair b hbx hby) t
    simp only [mem_filter] at p q
    tauto
  have hF : F={A,B,X,D,E} := by rw [←hrem,insert_erase hX',insert_erase hB',insert_erase hA]
  have he' : F={A,B,D,E,X} := by rw [hF];ext; simp only [mem_insert,mem_singleton];tauto
  apply hn
  apply give5 he' ha hb (by intro h;rw [h] at hab';norm_num at hab')
  rw [heq]
  have sc (Y) : avail Y a b ⊆ Y := filter_subset _ _
  exact triFive ((hg D hD).sub (sc _)) ((hg E hE).sub (sc _))
    (((hg X hX).sub sdiff_subset).row hsX)
    (lower (hg D hD) (hs D hD) haD hbD hab') (lower (hg E hE) (hs E hE) haE hbE hab')
    (Disjoint.mono (sc D) (sc E) (hd D hD E hE hDE))
    (Disjoint.mono sdiff_subset (sc E) hXE) (Disjoint.mono sdiff_subset (sc D) hXD)
    (thin (hg X hX) (hg D hD) (hs D hD) haD hbD hx hy hxy hax hay hbx hby hab')
    (thin (hg X hX) (hg E hE) (hs E hE) haE hbE hx hy hxy hax hay hbx hby hab')

theorem transversal {F : Finset (Finset ℂ)} (hf : F.card ≤ 5) (hs : ∀ X∈F, X.card=5)
    (hg : ∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) :
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R := by
  have good : Good F := by
    by_cases h : F.card=5
    · exact full5 h hs hg
    choose! G g1 g2 using fun (X : Finset ℂ) (hX : X∈F) => exists_subset_card_eq (show 4 ≤ X.card by rw [hs X hX]; decide)
    have hcard : (F.image G).card ≤ 4 := card_image_le.trans (by omega)
    have hsize : ∀ X∈F.image G, X.card=4 := by rintro _ h;obtain ⟨X,hX,rfl⟩ := mem_image.mp h;exact g2 X hX
    have hAP : ∀ X∈F.image G, AP X := by
      rintro _ h;obtain ⟨X,hX,rfl⟩ := mem_image.mp h;exact AP.sub (hg X hX) (g1 X hX)
    obtain ⟨R,hR,hi,hh⟩ := FourRows.transversal hcard hsize hAP
    refine ⟨R,hi,?_⟩
    intro X hX
    obtain ⟨r,hr,hrr⟩ := hh (G X) (mem_image_of_mem G hX)
    exact ⟨r,g1 X hX hr,hrr⟩
  obtain ⟨R,hi,hr⟩ := good
  refine ⟨R ∩ F.biUnion id,inter_subset_right,?_,?_⟩
  · exact fun x hx y hy => hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  intro X hX
  obtain ⟨r,hrX,hrR⟩ := hr X hX
  exact ⟨r,hrX,mem_inter.mpr ⟨hrR,mem_biUnion.mpr ⟨X,hX,hrX⟩⟩⟩
#print axioms transversal

end FiveRows
