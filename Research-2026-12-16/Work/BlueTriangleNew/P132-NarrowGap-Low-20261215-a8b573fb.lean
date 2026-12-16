import Mathlib


private def pm132V (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ := x.ofLp i

theorem pm132TwoHopSaturated (x y z : EuclideanSpace ℝ (Fin 2)) (t s : ℝ)
    (hlo : 2*t ≤ s) (hxy : dist x y ≤ t) (hyz : dist y z ≤ t) (hxz : s ≤ dist x z) :
    dist x y=t ∧ dist y z=t ∧ dist x z=2*t ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), dist x u ≤ t → dist u z ≤ t → u=y := by
  have htri := dist_triangle x y z
  have he₁ : dist x y=t := by linarith
  have he₂ : dist y z=t := by linarith
  have he₃ : dist x z=2*t := by linarith
  refine ⟨he₁, he₂, he₃, ?_⟩
  intro u hu₁ hu₂
  have hu₃ := dist_triangle x u z
  have hEu₁ : dist x u=t := by linarith
  have hEu₂ : dist u z=t := by linarith
  have hPar (v : EuclideanSpace ℝ (Fin 2)) :
      2*(dist x v^2+dist v z^2)=dist x z^2+
        (pm132V x 0+pm132V z 0-2*pm132V v 0)^2+
        (pm132V x 1+pm132V z 1-2*pm132V v 1)^2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,Real.dist_eq,sq_abs,pm132V]
    ring
  have hQ0 (v : EuclideanSpace ℝ (Fin 2)) (hv₁ : dist x v=t) (hv₂ : dist v z=t) :
      (pm132V x 0+pm132V z 0-2*pm132V v 0)=0 ∧
        (pm132V x 1+pm132V z 1-2*pm132V v 1)=0 := by
    have hp := hPar v
    rw [hv₁,hv₂,he₃] at hp
    constructor
    · have h₀ : (pm132V x 0+pm132V z 0-2*pm132V v 0)^2=0 := by
        nlinarith only [hp,sq_nonneg (pm132V x 1+pm132V z 1-2*pm132V v 1)]
      simpa [pow_two] using h₀
    · have h₁ : (pm132V x 1+pm132V z 1-2*pm132V v 1)^2=0 := by
        nlinarith only [hp,sq_nonneg (pm132V x 0+pm132V z 0-2*pm132V v 0)]
      simpa [pow_two] using h₁
  rcases hQ0 y he₁ he₂ with ⟨hy₀,hy₁⟩
  rcases hQ0 u hEu₁ hEu₂ with ⟨hu₀,hu₁⟩
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change pm132V u 0=pm132V y 0
    linarith only [hy₀,hu₀]
  · change pm132V u 1=pm132V y 1
    linarith only [hy₁,hu₁]

theorem pm132UniqueSupport (x₁ y₁ x₂ y₂ x y : ℝ)
    (hneq : (x,y) ≠ (x₁,y₁)) (hl : x₁<x₂)
    (hball : (x-x₂)^2+(y-y₂)^2 ≤ (x₁-x₂)^2+(y₁-y₂)^2) :
    x₁+(y₂-y₁)/(x₂-x₁)*y₁ < x+(y₂-y₁)/(x₂-x₁)*y := by
  have hδ : 0 < (x-x₁)^2+(y-y₁)^2 := by
    by_contra! hn
    have hx0 : (x-x₁)^2 = 0 := by nlinarith [sq_nonneg (y-y₁)]
    have hy0 : (y-y₁)^2 = 0 := by nlinarith [sq_nonneg (x-x₁)]
    exact hneq (Prod.ext (sub_eq_zero.mp (by simpa [pow_two] using hx0)) (sub_eq_zero.mp (by simpa [pow_two] using hy0)))
  suffices h : x₁*(x₂-x₁)+(y₂-y₁)*y₁ < x*(x₂-x₁)+(y₂-y₁)*y by
    have hp : 0<x₂-x₁ := sub_pos.mpr hl
    by_contra! hf
    have hm := mul_le_mul_of_nonneg_right hf hp.le
    apply (not_le_of_gt h)
    convert hm using 1 <;> field_simp <;> ring
  nlinarith only [hball,hδ]



open scoped Affine

theorem pm132OffLinePropagation (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (a b c : EuclideanSpace ℝ (Fin 2)) (t s : ℝ)
    (hlo : 2*t ≤ s) (hab : dist a b ≤ t) (hbc : dist b c ≤ t)
    (ha : a∈L) (hb : b∈L) (hc : c∉L) (hne : a ≠ b)
    (hgap : t < dist a c → s ≤ dist a c) :
    dist a c ≤ t := by
  by_contra! hn
  have hp := hgap hn
  have ht := dist_triangle a b c
  have he : dist a b + dist b c = dist a c := by linarith
  have hcont := ((dist_add_dist_eq_iff).mp he).right_mem_affineSpan_of_left_ne hne
  exact hc ((affineSpan_pair_le_of_mem_of_mem ha hb) hcont)



theorem pm132ReachStaysOnLine {V : Type*} (near : V → V → Prop) (line : Set V)
    (propagate : ∀ ⦃a b c⦄, a∈line → b∈line → c∉line → near a b → near b c → near a c)
    {x : V} (hx : x∈line) (hseed : ∀ c, c∉line → ¬near x c)
    {v : V} (hpath : Relation.ReflTransGen near x v) :
    v∈line ∧ ∀ c, c∉line → ¬near v c := by
  induction hpath with
  | refl => exact ⟨hx,hseed⟩
  | @tail a b hxa hab ih =>
    have hb : b∈line := by
      by_contra hnot
      exact ih.2 b hnot hab
    refine ⟨hb,?_⟩
    intro c hnot hbc
    exact ih.2 c hnot (propagate ih.1 hb hnot hab hbc)

theorem pm132LocalCliqueToGlobal {V : Type*} (near : V → V → Prop)
    {x : V} (hx : near x x)
    (hlocal : ∀ ⦃a b⦄, Relation.ReflTransGen near x a → near x a → near a b → near x b)
    {v : V} (hpath : Relation.ReflTransGen near x v) : near x v := by
  induction hpath with
  | refl => exact hx
  | @tail a b hxa hab ih => exact hlocal hxa ih hab


open scoped Affine

theorem pm132ReachLineOfFailure (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (t s : ℝ) (ht : 0<t) (hlo : 2*t ≤ s)
    (hgap : ∀ a∈A, ∀ b∈A, t < dist a b → s ≤ dist a b)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hxA : x∈A) (hyA : y∈A) (hzA : z∈A)
    (hxy : dist x y ≤ t) (hyz : dist y z ≤ t) (hxz : t < dist x z)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Relation.ReflTransGen (fun a b => a∈A ∧ b∈A ∧ dist a b ≤ t) y v) :
    v ∈ line[ℝ,x,z] := by
  let L := line[ℝ,x,z]
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop :=
    fun a b => a∈A ∧ b∈A ∧ dist a b ≤ t
  obtain ⟨ha,hb,hc,honly⟩ := pm132TwoHopSaturated x y z t s hlo hxy hyz (hgap _ hxA _ hzA hxz)
  have hx : x∈L := left_mem_affineSpan_pair _ _ _
  have hz : z∈L := right_mem_affineSpan_pair _ _ _
  have htri : dist x y+dist y z=dist x z := by linarith
  have hy : y∈L := ((dist_add_dist_eq_iff).mp htri).mem_affineSpan
  have hxyne : x ≠ y := by
    intro h
    rw [h,dist_self] at ha
    linarith
  have hzyne : z ≠ y := by
    intro h
    rw [h,dist_self] at hb
    linarith
  have hseed (c) (hn : c∉L) : ¬r y c := by
    rintro ⟨hyc,hcA,hd⟩
    have hxc := pm132OffLinePropagation L x y c t s hlo hxy hd hx hy hn hxyne
      (hgap _ hxA _ hcA)
    have hzc := pm132OffLinePropagation L z y c t s hlo (by simpa [dist_comm] using hyz)
      hd hz hy hn hzyne (hgap _ hzA _ hcA)
    have he := honly c hxc (by simpa [dist_comm] using hzc)
    exact hn (he.symm ▸ hy)
  change v ∈ (L : Set (EuclideanSpace ℝ (Fin 2)))
  apply (pm132ReachStaysOnLine r (↑L) ?_ hy hseed hv).1
  intro a b c haL hbL hcL hab hbc
  rcases hab with ⟨haA,hbA,had⟩
  rcases hbc with ⟨_,hcA,hbd⟩
  refine ⟨haA,hcA,?_⟩
  by_cases h : a=b
  · simpa [h] using hbd
  · exact pm132OffLinePropagation L a b c t s hlo had hbd haL hbL hcL h
      (hgap _ haA _ hcA)



open scoped Classical

theorem pm132SlopePairCount {V : Type*} (E : Finset (V × V)) (y : V → ℝ)
    (slope : V × V → ℝ)
    (hs : Set.InjOn slope (↑E : Set (V × V)))
    (horder : ∀ p ∈ E, ∀ q ∈ E, slope p < slope q →
      (p.1=q.1 ∨ y q.1<y p.1) ∧ (p.2=q.2 ∨ y p.2<y q.2)) :
    E.card ≤ (E.image Prod.fst).card + (E.image Prod.snd).card - 1 := by
  classical
  by_cases hE : E = ∅
  · simp [hE]
  let L := E.image Prod.fst
  let R := E.image Prod.snd
  let rank (p : V × V) := (L.filter fun v => y p.1 < y v).card +
    (R.filter fun v => y v < y p.2).card
  have memL (p : V × V) (hp : p∈E) : p.1∈L := Finset.mem_image_of_mem _ hp
  have memR (p : V × V) (hp : p∈E) : p.2∈R := Finset.mem_image_of_mem _ hp
  have hB (p : V × V) (hp : p∈E) :
      rank p < L.card+R.card-1 := by
    have ha : (L.filter fun v => y p.1 < y v).card < L.card := by
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩)
      intro he
      have hm : p.1∈L.filter (fun v => y p.1 < y v) := he.symm ▸ memL p hp
      exact (lt_irrefl _) ((Finset.mem_filter.mp hm).2)
    have hb : (R.filter fun v => y v < y p.2).card < R.card := by
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩)
      intro he
      have hm : p.2∈R.filter (fun v => y v < y p.2) := he.symm ▸ memR p hp
      exact (lt_irrefl _) ((Finset.mem_filter.mp hm).2)
    dsimp only [rank]
    omega
  have hi (p q : V×V) (hp : p∈E) (hq : q∈E) (h : slope p < slope q) :
      rank p < rank q := by
    rcases horder p hp q hq h with ⟨h₁,h₂⟩
    have hf : (L.filter fun v => y p.1 < y v).card ≤ (L.filter fun v => y q.1 < y v).card := by
      rcases h₁ with e|a
      · simp [e]
      · apply Finset.card_le_card
        intro v hv
        obtain ⟨hv', hv''⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv',a.trans hv''⟩
    have hg : (R.filter fun v => y v < y p.2).card ≤ (R.filter fun v => y v < y q.2).card := by
      rcases h₂ with e|a
      · simp [e]
      · apply Finset.card_le_card
        intro v hv
        obtain ⟨hv', hv''⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv',hv''.trans a⟩
    rcases h₁ with e|ha
    · rcases h₂ with e'|hb
      · have hEq : p=q := Prod.ext e e'
        exact False.elim ((lt_irrefl _) (hEq ▸ h))
      · have hg' : (R.filter fun v => y v < y p.2).card < (R.filter fun v => y v < y q.2).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_,?_⟩
          · intro v hv
            obtain ⟨hv', hv''⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hv',hv''.trans hb⟩
          · intro he
            have hm : p.2∈R.filter (fun v => y v < y q.2) := Finset.mem_filter.mpr ⟨memR p hp,hb⟩
            have hm' : p.2∈R.filter (fun v => y v < y p.2) := he.symm ▸ hm
            exact (lt_irrefl _) ((Finset.mem_filter.mp hm').2)
        dsimp only [rank]
        omega
    · have hf' : (L.filter fun v => y p.1 < y v).card < (L.filter fun v => y q.1 < y v).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_,?_⟩
        · intro v hv
          obtain ⟨hv', hv''⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv',ha.trans hv''⟩
        · intro he
          have hm : p.1∈L.filter (fun v => y q.1 < y v) := Finset.mem_filter.mpr ⟨memL p hp,ha⟩
          have hm' : p.1∈L.filter (fun v => y p.1 < y v) := he.symm ▸ hm
          exact (lt_irrefl _) ((Finset.mem_filter.mp hm').2)
      dsimp only [rank]
      omega
  have hinj : Set.InjOn rank (↑E : Set (V×V)) := by
    intro p hp q hq he
    rcases lt_trichotomy (slope p) (slope q) with h|h|h
    · exact False.elim ((hi p q hp hq h).ne he)
    · exact hs hp hq h
    · exact False.elim ((hi q p hq hp h).ne he.symm)
  calc
    E.card = (E.image rank).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (L.card+R.card-1)).card := Finset.card_le_card (by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hB p hp))
    _ = _ := by simp [L,R]


open scoped Classical

theorem pm132OrientedSupportBound {V : Type*} (A : Finset V) (E : Finset (V × V))
    (x y : V → ℝ) (slope : V × V → ℝ)
    (valid : ∀ p ∈ E, p.1∈A ∧ p.2∈A ∧ x p.1 < x p.2)
    (hleft : ∀ p ∈ E, ∀ z ∈ A, z ≠ p.1 →
      x p.1+slope p*y p.1 < x z+slope p*y z)
    (hright : ∀ p ∈ E, ∀ z ∈ A, z ≠ p.2 →
      x z+slope p*y z < x p.2+slope p*y p.2) :
    E.card ≤ A.card := by
  classical
  by_cases hne : E.Nonempty
  · let L := E.image Prod.fst
    let R := E.image Prod.snd
    have hinj : Set.InjOn slope (↑E : Set (V×V)) := by
      intro p hp q hq he
      apply Prod.ext
      · by_contra hd
        have h₁ := hleft p hp q.1 (valid q hq).1 (fun e => hd e.symm)
        have h₂ := hleft q hq p.1 (valid p hp).1 hd
        rw [he] at h₁
        linarith only [h₁,h₂]
      · by_contra hd
        have h₁ := hright p hp q.2 (valid q hq).2.1 (fun e => hd e.symm)
        have h₂ := hright q hq p.2 (valid p hp).2.1 hd
        rw [he] at h₁
        linarith only [h₁,h₂]
    have horder (p) (hp : p∈E) (q) (hq : q∈E) (h : slope p<slope q) :
        (p.1=q.1 ∨ y q.1<y p.1) ∧ (p.2=q.2 ∨ y p.2<y q.2) := by
      constructor
      · by_cases hd : p.1=q.1
        · exact Or.inl hd
        right
        by_contra! hy
        have h₁ := hleft p hp q.1 (valid q hq).1 (fun e => hd e.symm)
        have h₂ := hleft q hq p.1 (valid p hp).1 hd
        nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy)]
      · by_cases hd : p.2=q.2
        · exact Or.inl hd
        right
        by_contra! hy
        have h₁ := hright p hp q.2 (valid q hq).2.1 (fun e => hd e.symm)
        have h₂ := hright q hq p.2 (valid p hp).2.1 hd
        nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy)]
    have hExt (z : V) (hz : z∈L∩R) :
        (∀ w∈A, w ≠ z → y w<y z) ∨ (∀ w∈A, w ≠ z → y z<y w) := by
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hz
      obtain ⟨p,hp,hp₀⟩ := Finset.mem_image.mp hl
      obtain ⟨q,hq,hq₀⟩ := Finset.mem_image.mp hr
      change p.1=z at hp₀
      change q.2=z at hq₀
      have hdiff : slope p ≠ slope q := by
        intro he
        have hEq := hinj hp hq he
        have h := (valid p hp).2.2
        rw [hp₀, hEq, hq₀] at h
        exact (lt_irrefl _) h
      rcases lt_or_gt_of_ne hdiff with h|h
      · left
        intro w hw hd
        have h₁ := hleft p hp w hw (by simpa [hp₀] using hd)
        have h₂ := hright q hq w hw (by simpa [hq₀] using hd)
        rw [hp₀] at h₁
        rw [hq₀] at h₂
        by_contra! hy
        nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy)]
      · right
        intro w hw hd
        have h₁ := hleft p hp w hw (by simpa [hp₀] using hd)
        have h₂ := hright q hq w hw (by simpa [hq₀] using hd)
        rw [hp₀] at h₁
        rw [hq₀] at h₂
        by_contra! hy
        nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy)]
    obtain ⟨lo,hlo,hlole⟩ := Finset.exists_min_image E slope hne
    obtain ⟨hi,hhi,hile⟩ := Finset.exists_max_image E slope hne
    have hmin (p) (hp : p∈E) : y p.1 ≤ y lo.1 ∧ y lo.2 ≤ y p.2 := by
      rcases (hlole p hp).lt_or_eq with h|h
      · obtain ⟨h₁,h₂⟩ := horder lo hlo p hp h
        exact ⟨h₁.elim (fun e => by simp[e]) le_of_lt,
          h₂.elim (fun e => by simp[e]) le_of_lt⟩
      · have he := hinj hlo hp h
        simp [he]
    have hmax (p) (hp : p∈E) : y hi.1 ≤ y p.1 ∧ y p.2 ≤ y hi.2 := by
      rcases (hile p hp).lt_or_eq with h|h
      · obtain ⟨h₁,h₂⟩ := horder p hp hi hhi h
        exact ⟨h₁.elim (fun e => by simp[e]) le_of_lt,
          h₂.elim (fun e => by simp[e]) le_of_lt⟩
      · have he := hinj hp hhi h
        simp [he]
    have hLm : L ⊆ A := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact (valid p hp).1
    have hRm : R ⊆ A := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact (valid p hp).2.1
    have hTopBottom (z w : V) (hz : z∈L∩R) (hw : w∈L∩R)
        (top : ∀ v∈A, v ≠ z → y v<y z) (bot : ∀ v∈A, v ≠ w → y w<y v) : False := by
      obtain ⟨pz,hpz,ez⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      obtain ⟨qz,hqz,fz⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      obtain ⟨pw,hpw,ew⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
      obtain ⟨qw,hqw,fw⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      change pz.1=z at ez
      change qz.2=z at fz
      change pw.1=w at ew
      change qw.2=w at fw
      have h₁ : lo.1=z := by
        by_contra hn
        have ht := top lo.1 (valid lo hlo).1 hn
        have he := (hmin pz hpz).1
        rw [ez] at he
        exact (not_lt_of_ge he) ht
      have h₂ : lo.2=w := by
        by_contra hn
        have ht := bot lo.2 (valid lo hlo).2.1 hn
        have he := (hmin qw hqw).2
        rw [fw] at he
        exact (not_lt_of_ge he) ht
      have h₃ : hi.1=w := by
        by_contra hn
        have ht := bot hi.1 (valid hi hhi).1 hn
        have he := (hmax pw hpw).1
        rw [ew] at he
        exact (not_lt_of_ge he) ht
      have h₄ : hi.2=z := by
        by_contra hn
        have ht := top hi.2 (valid hi hhi).2.1 hn
        have he := (hmax qz hqz).2
        rw [fz] at he
        exact (not_lt_of_ge he) ht
      have hu := (valid lo hlo).2.2
      have hv := (valid hi hhi).2.2
      rw [h₁,h₂] at hu
      rw [h₃,h₄] at hv
      exact (lt_irrefl _) (hu.trans hv)
    have lone : (L∩R).card ≤ 1 := Finset.card_le_one_iff.mpr (fun {z w} hz hw => by
      by_contra hd
      have hzA := hLm (Finset.mem_inter.mp hz).1
      have hwA := hLm (Finset.mem_inter.mp hw).1
      rcases hExt z hz with hZ|hZ <;> rcases hExt w hw with hW|hW
      · exact (lt_irrefl _) ((hZ w hwA (fun e => hd e.symm)).trans (hW z hzA hd))
      · exact hTopBottom z w hz hw hZ hW
      · exact hTopBottom w z hw hz hW hZ
      · exact (lt_irrefl _) ((hZ w hwA (fun e => hd e.symm)).trans (hW z hzA hd)))
    have hC := pm132SlopePairCount E y slope hinj horder
    have hU := Finset.card_union_add_card_inter L R
    have hU' : (L∪R).card ≤ A.card := Finset.card_le_card (Finset.union_subset hLm hRm)
    change E.card ≤ L.card+R.card-1 at hC
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]



open scoped Classical BigOperators

private def pm132Horiz (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :=
  v.ofLp 0 + θ*v.ofLp 1

private def pm132Vert (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :=
  v.ofLp 1 - θ*v.ofLp 0

theorem pm132GenericHoriz (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ θ : ℝ, Set.InjOn (pm132Horiz θ) (↑A : Set (EuclideanSpace ℝ (Fin 2))) := by
  let bad := A.offDiag.image (fun p =>
    (p.2.ofLp 0-p.1.ofLp 0)/(p.1.ofLp 1-p.2.ofLp 1))
  let θ := (∑ r ∈ bad, |r|)+1
  have hθ : θ∉bad := by
    intro hm
    have hh : |θ| ≤ ∑ r ∈ bad, |r| := Finset.single_le_sum (fun r _ => abs_nonneg r) hm
    have hg := le_abs_self θ
    dsimp only [θ] at hg
    linarith only [hh,hg]
  refine ⟨θ,?_⟩
  intro a ha b hb he
  change a∈A at ha
  change b∈A at hb
  by_cases h : a.ofLp 1=b.ofLp 1
  · apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change a.ofLp 0=b.ofLp 0
      dsimp [pm132Horiz] at he
      rw [h] at he
      linarith
    · exact h
  · exfalso
    apply hθ
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,fun hx => h (congrArg (fun x => x.ofLp 1) hx)⟩,?_⟩
    dsimp [pm132Horiz] at he
    exact ((eq_div_iff (sub_ne_zero.mpr h)).2 (by nlinarith only [he])).symm

theorem pm132ProjectionSquares (θ : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    (pm132Horiz θ a-pm132Horiz θ b)^2+(pm132Vert θ a-pm132Vert θ b)^2 =
      (1+θ^2)*dist a b^2 := by
  simp [pm132Horiz,pm132Vert,EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,sq_abs]
  ring


open scoped Classical

theorem pm132ProjectedDiameterCount (θ : ℝ) (A : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (hdom : ∀ a∈A, ∀ b∈A, dist a b ≤ t)
    (h0 : 0 ≤ t) :
    (A.offDiag.filter (fun p => dist p.1 p.2=t ∧
      pm132Horiz θ p.1 < pm132Horiz θ p.2)).card ≤ A.card := by
  let X := pm132Horiz θ
  let Y := pm132Vert θ
  let E := A.offDiag.filter (fun p => dist p.1 p.2=t ∧ X p.1 < X p.2)
  let m (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (Y p.2-Y p.1)/(X p.2-X p.1)
  have eqPt {a b : EuclideanSpace ℝ (Fin 2)}
      (hX : X a=X b) (hY : Y a=Y b) : a=b := by
    have he := pm132ProjectionSquares θ a b
    change (X a-X b)^2+(Y a-Y b)^2=(1+θ^2)*dist a b^2 at he
    rw [hX,hY] at he
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
    have hpos : 0<1+θ^2 := by positivity
    have hd : dist a b^2=0 := (mul_eq_zero.mp he.symm).resolve_left hpos.ne'
    exact dist_eq_zero.mp (by simpa [pow_two] using hd)
  have hMem (p) (hp : p∈E) :
      p.1∈A ∧ p.2∈A ∧ dist p.1 p.2=t ∧ X p.1<X p.2 := by
    have he := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_offDiag.mp he.1).1,(Finset.mem_offDiag.mp he.1).2.1,he.2⟩
  apply pm132OrientedSupportBound A E X Y m
  · intro p hp
    exact ⟨(hMem p hp).1,(hMem p hp).2.1,(hMem p hp).2.2.2⟩
  · intro p hp z hz hzne
    have he := hMem p hp
    have hball := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hdom z hz p.2 he.2.1) 2) (by positivity : 0 ≤ 1+θ^2)
    rw [←pm132ProjectionSquares, ←he.2.2.1, ←pm132ProjectionSquares] at hball
    exact pm132UniqueSupport (X p.1) (Y p.1) (X p.2) (Y p.2) (X z) (Y z)
      (fun hz => hzne (eqPt (congrArg Prod.fst hz) (congrArg Prod.snd hz))) he.2.2.2 hball
  · intro p hp z hz hzne
    have he := hMem p hp
    have hball := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hdom z hz p.1 he.1) 2) (by positivity : 0 ≤ 1+θ^2)
    rw [←pm132ProjectionSquares, ←he.2.2.1,dist_comm p.1 p.2, ←pm132ProjectionSquares] at hball
    have hball' : (-X z-(-X p.1))^2+(-Y z-(-Y p.1))^2 ≤ (-X p.2-(-X p.1))^2+(-Y p.2-(-Y p.1))^2 := by
      nlinarith only [hball]
    have h := pm132UniqueSupport (-X p.2) (-Y p.2) (-X p.1) (-Y p.1) (-X z) (-Y z)
      (fun h => hzne (eqPt (neg_injective (congrArg Prod.fst h))
        (neg_injective (congrArg Prod.snd h)))) (by linarith [he.2.2.2]) hball'
    have hm : (-Y p.1-(-Y p.2))/(-X p.1-(-X p.2)) = m p := by
      dsimp [m]
      congr 1 <;> ring
    rw [hm] at h
    linarith only [h]


open scoped Affine Classical

theorem pm132LineNeighborUnique (θ : ℝ) (t : ℝ) (ht : 0<t)
    {a b c p q : EuclideanSpace ℝ (Fin 2)}
    (ha : a∈line[ℝ,p,q]) (hb : b∈line[ℝ,p,q]) (hc : c∈line[ℝ,p,q])
    (hd₁ : dist a b=t) (hd₂ : dist a c=t)
    (hx₁ : pm132Horiz θ a<pm132Horiz θ b) (hx₂ : pm132Horiz θ a<pm132Horiz θ c) :
    b=c := by
  have hn : a ≠ b := fun h => (lt_irrefl _) (h ▸ hx₁)
  have he := affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hn
  rw [←he] at hc
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  have hd := dist_lineMap_left a b r
  rw [hr,dist_comm c a,hd₂,hd₁,Real.norm_eq_abs] at hd
  have hnrm : |r|=1 := by
    have hq : |r| * t = 1*t := by linarith
    exact (mul_right_cancel₀ ht.ne') hq
  have hX : pm132Horiz θ c =
      (1-r)*pm132Horiz θ a+r*pm132Horiz θ b := by
    rw [←hr,AffineMap.lineMap_apply_module]
    simp only [pm132Horiz,WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hpos : 0<r := by
    by_contra! h
    nlinarith only [hX,hx₂,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx₁.le)]
  rw [abs_of_pos hpos] at hnrm
  simpa [hnrm] using hr

theorem pm132ProjectedCollinearCount (θ : ℝ) (A : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (ht : 0<t) {p q : EuclideanSpace ℝ (Fin 2)} (hA : ∀ a∈A, a∈line[ℝ,p,q]) :
    (A.offDiag.filter (fun w => dist w.1 w.2=t ∧ pm132Horiz θ w.1<pm132Horiz θ w.2)).card ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun w => dist w.1 w.2=t ∧ pm132Horiz θ w.1<pm132Horiz θ w.2)
  have hm (w) (hw : w∈E) : w.1∈A ∧ w.2∈A ∧ dist w.1 w.2=t ∧ pm132Horiz θ w.1<pm132Horiz θ w.2 := by
    have he := Finset.mem_filter.mp hw
    exact ⟨(Finset.mem_offDiag.mp he.1).1,(Finset.mem_offDiag.mp he.1).2.1,he.2⟩
  have hinj : Set.InjOn (Prod.fst : (EuclideanSpace ℝ (Fin 2)×EuclideanSpace ℝ (Fin 2)) → _)
      (↑E : Set _) := by
    intro u hu v hv h
    obtain ⟨hu₁,hu₂,huD,huX⟩ := hm u hu
    obtain ⟨hv₁,hv₂,hvD,hvX⟩ := hm v hv
    change u.1=v.1 at h
    rw [←h] at hvD hvX
    exact Prod.ext h (pm132LineNeighborUnique θ t ht (hA _ hu₁) (hA _ hu₂) (hA _ hv₂)
      huD hvD huX hvX)
  calc
    E.card = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ A.card := Finset.card_le_card (by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      exact (hm w hw).1)



open scoped Classical BigOperators

theorem pm132FiberCount {V W K : Type*} [DecidableEq K] (A : Finset V) (E : Finset W)
    (a : V→K) (e : W→K)
    (maps : (↑E : Set W).MapsTo e (A.image a))
    (hb : ∀ k∈A.image a, (E.filter (fun w => e w=k)).card ≤ (A.filter (fun v => a v=k)).card) :
    E.card ≤ A.card := by
  rw [Finset.card_eq_sum_card_fiberwise maps, Finset.card_eq_sum_card_image a A]
  exact Finset.sum_le_sum hb

theorem pm132OrientedDoubleCount {V : Type*} (A : Finset V) (x : V→ℝ)
    (hinj : Set.InjOn x (↑A : Set V)) (P : V→V→Prop)
    (hs : ∀ a b, P a b ↔ P b a) :
    (A.offDiag.filter (fun p => P p.1 p.2)).card =
       2*(A.offDiag.filter (fun p => P p.1 p.2 ∧ x p.1<x p.2)).card := by
  classical
  let B := A.offDiag.filter (fun p => P p.1 p.2)
  let E := A.offDiag.filter (fun p => P p.1 p.2 ∧ x p.1<x p.2)
  let F := E.image Prod.swap
  have hswap : Function.Injective (Prod.swap : V×V→V×V) :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  have hf : F.card = E.card := Finset.card_image_of_injective _ hswap
  have hF (p : V×V) : p∈F ↔ p∈B ∧ x p.2<x p.1 := by
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq₁,hq₂,hqne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq).1
      obtain ⟨hqp,hqx⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq₂,hq₁,hqne.symm⟩,
        (hs _ _).mp hqp⟩,hqx⟩
    · rintro ⟨hp,hpx⟩
      obtain ⟨hp₁,hp₂,hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
      obtain hpp := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨p.swap,Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hp₂,hp₁,hpne.symm⟩,(hs _ _).mp hpp,hpx⟩,Prod.swap_swap _⟩
  have hE (p : V×V) : p∈E ↔ p∈B ∧ x p.1<x p.2 := by
    simp only [E,B,Finset.mem_filter]
    tauto
  have hU : E∪F=B := by
    ext p
    rw [Finset.mem_union,hE,hF]
    constructor
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
    · intro hp
      obtain ⟨hp₁,hp₂,hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
      rcases lt_or_gt_of_ne (fun h => hpne (hinj hp₁ hp₂ h)) with h|h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h⟩
  have hd : Disjoint E F := Finset.disjoint_left.mpr (fun p hp hq =>
    (lt_irrefl _) (((hE p).mp hp).2.trans ((hF p).mp hq).2))
  change B.card=2*E.card
  rw [←hU, Finset.card_union_of_disjoint hd, hf]
  omega


open scoped Classical Affine BigOperators

theorem pm132AdjacentGapCount (A : Finset (EuclideanSpace ℝ (Fin 2))) (t s : ℝ)
    (ht : 0<t) (hlo : 2*t ≤ s)
    (hgap : ∀ a∈A, ∀ b∈A, t<dist a b → s ≤ dist a b) :
    (A.offDiag.filter (fun p => dist p.1 p.2=t)).card ≤ 2*A.card := by
  classical
  obtain ⟨θ,hθ⟩ := pm132GenericHoriz A
  let X := pm132Horiz θ
  let V := EuclideanSpace ℝ (Fin 2)
  let r : V→V→Prop := fun a b => a∈A ∧ b∈A ∧ dist a b ≤ t
  let R := Relation.ReflTransGen r
  let label (v : V) := A.filter (fun w => R v w)
  let E := A.offDiag.filter (fun z => dist z.1 z.2=t ∧ X z.1<X z.2)
  have rsymm {a b : V} (h : r a b) : r b a := ⟨h.2.1,h.1,dist_comm a b ▸ h.2.2⟩
  have Rsymm {a b : V} (h : R a b) : R b a := by
    change Relation.ReflTransGen r a b at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v hau huv ih => exact (Relation.ReflTransGen.single (rsymm huv)).trans ih
  have labelEq {u v : V} (h : R u v) : label u=label v := by
    ext x
    simp only [label,Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun e => (Rsymm h).trans e,fun e => h.trans e⟩
  have hmem (a w : V) (hw : w∈label a) : w∈A ∧ R a w := Finset.mem_filter.mp hw
  have labelFiber (p : V) (hp : p∈A) :
      A.filter (fun w => label w=label p)=label p := by
    ext w
    constructor
    · intro h
      have ⟨hw,he⟩ := Finset.mem_filter.mp h
      rw [← he]
      exact Finset.mem_filter.mpr ⟨hw,Relation.ReflTransGen.refl⟩
    · intro hw
      obtain ⟨hwA,hr⟩ := hmem p w hw
      exact Finset.mem_filter.mpr ⟨hwA,labelEq (Rsymm hr)⟩
  have hEdge (z : V×V) (hz : z∈E) : z.1∈A ∧ z.2∈A ∧ dist z.1 z.2=t ∧ X z.1<X z.2 := by
    have h := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_offDiag.mp h.1).1,(Finset.mem_offDiag.mp h.1).2.1,h.2⟩
  have hcard : E.card ≤ A.card := by
    apply pm132FiberCount A E label (fun z => label z.1)
      (fun z hz => Finset.mem_image_of_mem _ (hEdge z hz).1)
    intro B hB
    obtain ⟨p,hp,hpB⟩ := Finset.mem_image.mp hB
    subst B
    rw [labelFiber p hp]
    let F := (label p).offDiag.filter (fun z => dist z.1 z.2=t ∧ X z.1<X z.2)
    have hEF : E.filter (fun z => label z.1=label p) ⊆ F := by
      intro z hz
      obtain ⟨hzE,hzp⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha,hb,hd,hx⟩ := hEdge z hzE
      have hab : r z.1 z.2 := ⟨ha,hb,hd.le⟩
      have hr : R z.1 z.2 := Relation.ReflTransGen.single hab
      have hza : z.1∈label p := by
        rw [←hzp]
        exact Finset.mem_filter.mpr ⟨ha,Relation.ReflTransGen.refl⟩
      have hzb : z.2∈label p := by
        rw [←hzp, labelEq hr]
        exact Finset.mem_filter.mpr ⟨hb,Relation.ReflTransGen.refl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨hza,hzb,fun h => (lt_irrefl _) (h ▸ hx)⟩,hd,hx⟩
    apply (Finset.card_le_card hEF).trans
    by_cases hcl : ∀ a∈label p, ∀ b∈label p, dist a b ≤ t
    · exact pm132ProjectedDiameterCount θ (label p) t hcl ht.le
    · push_neg at hcl
      obtain ⟨a,ha,b,hb,hab⟩ := hcl
      obtain ⟨haA,hpa⟩ := hmem p a ha
      obtain ⟨hbA,hpb⟩ := hmem p b hb
      have hpath : R a b := (Rsymm hpa).trans hpb
      have hnaa : r a a := ⟨haA,haA,by rw [dist_self]; exact ht.le⟩
      have hn : ¬∀ u v, R a u → r a u → r u v → r a v := by
        intro hh
        have he := pm132LocalCliqueToGlobal r hnaa (fun {u v} => hh u v) hpath
        exact (not_le_of_gt hab) he.2.2
      push_neg at hn
      obtain ⟨u,v,hau,haU,huV,haV⟩ := hn
      have hav : t < dist a v :=
        lt_of_not_ge (fun hd => haV ⟨haA,huV.2.1,hd⟩)
      have hline (w : V) (hw : w∈label p) : w∈line[ℝ,a,v] := by
        have hpw := (hmem p w hw).2
        exact pm132ReachLineOfFailure A t s ht hlo hgap haA haU.2.1 huV.2.1
          haU.2.2 huV.2.2 hav ((Rsymm (hpa.trans hau)).trans hpw)
      exact pm132ProjectedCollinearCount θ (label p) t ht hline
  have hdouble := pm132OrientedDoubleCount A X hθ (fun a b => dist a b=t)
    (fun a b => by rw [dist_comm a b])
  rw [hdouble]
  exact Nat.mul_le_mul_left _ hcard


open scoped Classical

theorem pm132LowFrequencyImpossible
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (t s : ℝ)
    (ht : t ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (hprev : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d < s → d ≤ t)
    (hbig : 2*A.card < (A.offDiag.filter (fun p => dist p.1 p.2=t)).card)
    (hlo : 2*t ≤ s) : False := by
  have ht0 : 0<t := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
  have hgap (a) (ha : a∈A) (b) (hb : b∈A) (hgt : t<dist a b) : s ≤ dist a b := by
    by_contra! hlt
    have hne : a ≠ b := fun h => by
      rw [h,dist_self] at hgt
      linarith
    have hmem : dist a b∈A.offDiag.image (fun p => dist p.1 p.2) :=
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩,rfl⟩
    exact (not_le_of_gt hgt) (hprev _ hmem hlt)
  exact (not_le_of_gt hbig) (pm132AdjacentGapCount A t s ht0 hlo hgap)

