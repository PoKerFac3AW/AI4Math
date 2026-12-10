import Mathlib

namespace PM831

private theorem pm831_quartic_level_four_sum (B C a b c d : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : a^4 + B*a^2 + C*a = b^4 + B*b^2 + C*b)
    (h₂ : a^4 + B*a^2 + C*a = c^4 + B*c^2 + C*c)
    (h₃ : a^4 + B*a^2 + C*a = d^4 + B*d^2 + C*d) :
    a + b + c + d = 0 := by
  have slope (u v : ℝ) (huv : u ≠ v)
      (h : u^4 + B*u^2 + C*u = v^4 + B*v^2 + C*v) :
      u^3 + u^2*v + u*v^2 + v^3 + B*(u+v) + C = 0 := by
    have hh : (u-v)*(u^3+u^2*v+u*v^2+v^3+B*(u+v)+C) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr huv)
  have h₁' := slope a b hab h₁
  have h₂' := slope a c hac h₂
  have h₃' := slope a d had h₃
  have hc : a^2 + b^2 + c^2 + a*b + a*c + b*c + B = 0 := by
    have h : (b-c)*(a^2+b^2+c^2+a*b+a*c+b*c+B) = 0 := by
      linear_combination h₁' - h₂'
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc)
  have hd : a^2 + b^2 + d^2 + a*b + a*d + b*d + B = 0 := by
    have h : (b-d)*(a^2+b^2+d^2+a*b+a*d+b*d+B) = 0 := by
      linear_combination h₁' - h₃'
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbd)
  have hdiff : (c-d)*(a+b+c+d) = 0 := by linear_combination hc - hd
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hcd)

private theorem pm831_positive_parabola_no_four (a b c d u v r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : (a-u)^2 + (a^2-v)^2 = r)
    (h₂ : (b-u)^2 + (b^2-v)^2 = r)
    (h₃ : (c-u)^2 + (c^2-v)^2 = r)
    (h₄ : (d-u)^2 + (d^2-v)^2 = r) : False := by
  let B := 1 - 2*v
  let C := -2*u
  have eab : a^4+B*a^2+C*a = b^4+B*b^2+C*b := by
    dsimp [B,C]
    linear_combination h₁ - h₂
  have eac : a^4+B*a^2+C*a = c^4+B*c^2+C*c := by
    dsimp [B,C]
    linear_combination h₁ - h₃
  have ead : a^4+B*a^2+C*a = d^4+B*d^2+C*d := by
    dsimp [B,C]
    linear_combination h₁ - h₄
  linarith [pm831_quartic_level_four_sum B C a b c d hab hac had hbc hbd hcd eab eac ead]

private theorem pm831_parabola_radius (a b c : ℝ) :
    let u := -((a + b) * (a + c) * (b + c))/2
    let v := (1 + a^2 + b^2 + c^2 + a*b + a*c + b*c)/2
    let R := (1 + (a+b)^2)*(1 + (a+c)^2)*(1 + (b+c)^2)/4
    (a-u)^2 + (a^2-v)^2 = R ∧
      (b-u)^2 + (b^2-v)^2 = R ∧ (c-u)^2 + (c^2-v)^2 = R := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

private def pm831_factor (a b : ℕ) : ℕ := 1 + (a+b)^2

private theorem pm831_factor_fiber {T : Finset (ℕ × ℕ × ℕ)} (K : ℕ)
    (hT : ∀ t ∈ T, pm831_factor t.1 t.2.1 * pm831_factor t.1 t.2.2 *
      pm831_factor t.2.1 t.2.2 = K) :
    T.card ≤ K.divisors.card^2 := by
  let F (t : ℕ × ℕ × ℕ) := (pm831_factor t.1 t.2.1, pm831_factor t.1 t.2.2)
  suffices T.card ≤ (K.divisors ×ˢ K.divisors).card by simpa [pow_two] using this
  apply Finset.card_le_card_of_injOn F
  · intro t ht
    have h := hT t ht
    have hk : K ≠ 0 := by rw [← h]; unfold pm831_factor; positivity
    apply Finset.mem_product.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      exact ⟨⟨_, by rw [← h, mul_assoc]⟩, hk⟩
    · apply Nat.mem_divisors.mpr
      exact ⟨⟨pm831_factor t.1 t.2.1 * pm831_factor t.2.1 t.2.2, by dsimp [F]; rw [← h]; ring⟩, hk⟩
  · intro u hu v hv he
    have h₁ : pm831_factor u.1 u.2.1 = pm831_factor v.1 v.2.1 := congrArg Prod.fst he
    have h₂ : pm831_factor u.1 u.2.2 = pm831_factor v.1 v.2.2 := congrArg Prod.snd he
    have hh := (hT u hu).trans (hT v hv).symm
    rw [h₁,h₂] at hh
    have hpos : 0 < pm831_factor v.1 v.2.1 * pm831_factor v.1 v.2.2 := by
      unfold pm831_factor
      positivity
    have h₃ : pm831_factor u.2.1 u.2.2 = pm831_factor v.2.1 v.2.2 :=
      Nat.eq_of_mul_eq_mul_left hpos hh
    have hsum (i j k l : ℕ) (h : pm831_factor i j = pm831_factor k l) :
        i+j = k+l := by
      change 1 + (i+j)^2 = 1 + (k+l)^2 at h
      exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp (by omega)
    have s₁ := hsum _ _ _ _ h₁
    have s₂ := hsum _ _ _ _ h₂
    have s₃ := hsum _ _ _ _ h₃
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

abbrev Point := EuclideanSpace ℝ (Fin 2)

def parabola (t : ℝ) : Point := WithLp.toLp 2 ![t, t ^ 2]

theorem parabola_injective : Function.Injective parabola := by
  intro a b h
  exact congrArg (fun p : Point => p 0) h

theorem parabola_no_three (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({parabola a, parabola b, parabola c} : Set Point) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : parabola a ∈
    ({parabola a, parabola b, parabola c} : Set Point))).mp hcol
  obtain ⟨s, hs⟩ := hv (parabola b) (by simp)
  obtain ⟨t, ht⟩ := hv (parabola c) (by simp)
  have hs0 := congrArg (fun p : Point => p 0) hs
  have hs1 := congrArg (fun p : Point => p 1) hs
  have ht0 := congrArg (fun p : Point => p 0) ht
  have ht1 := congrArg (fun p : Point => p 1) ht
  simp [parabola, vadd_eq_add] at hs0 hs1 ht0 ht1
  have hz : (b - a) * (c - a) * (c - b) = 0 := by
    linear_combination (b - a) * ht1 - (c - a) * hs1 +
      t * v 1 * hs0 - s * v 1 * ht0
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm)) hz

theorem parabola_dist_sq (t : ℝ) (p : Point) :
    dist (parabola t) p ^ 2 = (t - p 0)^2 + (t^2 - p 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, parabola, Real.dist_eq]

theorem parabola_no_four (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬∃ p : Point, ∃ r : ℝ, ∀ z ∈ ({parabola a, parabola b, parabola c, parabola d} : Finset Point),
      dist z p = r := by
  rintro ⟨p, r, hr⟩
  have ha' : (a - p 0)^2 + (a^2 - p 1)^2 = r^2 := by
    rw [← parabola_dist_sq, hr (parabola a) (by simp)]
  have hb' : (b - p 0)^2 + (b^2 - p 1)^2 = r^2 := by
    rw [← parabola_dist_sq, hr (parabola b) (by simp)]
  have hc' : (c - p 0)^2 + (c^2 - p 1)^2 = r^2 := by
    rw [← parabola_dist_sq, hr (parabola c) (by simp)]
  have hd' : (d - p 0)^2 + (d^2 - p 1)^2 = r^2 := by
    rw [← parabola_dist_sq, hr (parabola d) (by simp)]
  exact pm831_positive_parabola_no_four a b c d (p 0) (p 1) (r^2)
    ha hb hc hd hab hac had hbc hbd hcd ha' hb' hc' hd'

def GenPos (X : Finset Point) : Prop :=
  (∀ T : Finset Point, T ⊆ X → T.card = 3 → ¬Collinear ℝ (T : Set Point)) ∧
  (∀ T : Finset Point, T ⊆ X → T.card = 4 →
    ¬∃ c : Point, ∃ r : ℝ, ∀ p ∈ T, dist p c = r)

/-- Every finite subset of the strictly positive parabola is in general position. -/
theorem positive_parabola_genpos (S : Finset ℝ) (hS : ∀ a ∈ S, 0 < a) :
    GenPos (S.image parabola) := by
  classical
  constructor
  · intro T hT hcard hcol
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hT (by simp : x ∈ ({x, y, z} : Finset Point)))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hT (by simp : y ∈ ({parabola a, y, z} : Finset Point)))
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hT (by simp : z ∈ ({parabola a, parabola b, z} : Finset Point)))
    exact parabola_no_three a b c (fun he => hxy (congrArg parabola he))
      (fun he => hxz (congrArg parabola he)) (fun he => hyz (congrArg parabola he))
      (by simpa using hcol)
  · intro T hT hcard
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_four.mp hcard
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hT (by simp : x ∈ ({x, y, z, w} : Finset Point)))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hT (by simp : y ∈ ({parabola a, y, z, w} : Finset Point)))
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hT (by simp : z ∈ ({parabola a, parabola b, z, w} : Finset Point)))
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hT (by simp : w ∈ ({parabola a, parabola b, parabola c, w} : Finset Point)))
    exact parabola_no_four a b c d (hS a ha) (hS b hb) (hS c hc) (hS d hd)
      (fun he => hxy (congrArg parabola he)) (fun he => hxz (congrArg parabola he))
      (fun he => hxw (congrArg parabola he)) (fun he => hyz (congrArg parabola he))
      (fun he => hyw (congrArg parabola he)) (fun he => hzw (congrArg parabola he))

theorem exists_genpos_card (n : ℕ) : ∃ X : Finset Point, X.card = n ∧ GenPos X := by
  classical
  let f (i : ℕ) : ℝ := (i : ℝ) + 1
  let S := (Finset.range n).image f
  have hf : Function.Injective f := by
    intro i j hij
    exact_mod_cast (show (i : ℝ) = (j : ℝ) by dsimp [f] at hij; linarith)
  refine ⟨S.image parabola, ?_, positive_parabola_genpos S ?_⟩
  · rw [Finset.card_image_of_injective _ parabola_injective,
      Finset.card_image_of_injective _ hf, Finset.card_range]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    dsimp [f]
    positivity

noncomputable def radiusSq (a b c : ℝ) : ℝ :=
  (1 + (a + b)^2) * (1 + (a + c)^2) * (1 + (b + c)^2) / 4

noncomputable def circumcenter (a b c : ℝ) : Point := WithLp.toLp 2
  ![-((a + b) * (a + c) * (b + c)) / 2,
    (1 + a^2 + b^2 + c^2 + a*b + a*c + b*c) / 2]

theorem radiusSq_pos (a b c : ℝ) : 0 < radiusSq a b c := by
  unfold radiusSq
  positivity

theorem parabola_circumcircle (a b c : ℝ) :
    ∀ p ∈ ({parabola a, parabola b, parabola c} : Finset Point),
      dist p (circumcenter a b c) = Real.sqrt (radiusSq a b c) := by
  intro p hp
  have h := pm831_parabola_radius a b c
  have hd : dist p (circumcenter a b c)^2 = radiusSq a b c := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [parabola_dist_sq, circumcenter, radiusSq] using h.1
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · simpa [parabola_dist_sq, circumcenter, radiusSq] using h.2.1
      · have he : p = parabola c := Finset.mem_singleton.mp hp
        subst p
        simpa [parabola_dist_sq, circumcenter, radiusSq] using h.2.2
  apply (sq_eq_sq₀ (dist_nonneg) (Real.sqrt_nonneg _)).mp
  exact hd.trans (Real.sq_sqrt (radiusSq_pos a b c).le).symm

/-- Any metric circumcircle of three distinct parabola points has the stated radius. -/
theorem parabola_radius_unique (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Point) (r : ℝ) (ha : dist (parabola a) p = r)
    (hb : dist (parabola b) p = r) (hc : dist (parabola c) p = r) :
    r = Real.sqrt (radiusSq a b c) := by
  let u := p 0
  let v := p 1
  have ea : (a-u)^2 + (a^2-v)^2 = r^2 := by rw [← parabola_dist_sq, ha]
  have eb : (b-u)^2 + (b^2-v)^2 = r^2 := by rw [← parabola_dist_sq, hb]
  have ec : (c-u)^2 + (c^2-v)^2 = r^2 := by rw [← parabola_dist_sq, hc]
  have slope (s t : ℝ) (hst : s ≠ t)
      (es : (s-u)^2 + (s^2-v)^2 = r^2)
      (et : (t-u)^2 + (t^2-v)^2 = r^2) :
      2*u + 2*(s+t)*v - (s+t)*(1+s^2+t^2) = 0 := by
    have he : (t-s)*(2*u + 2*(s+t)*v - (s+t)*(1+s^2+t^2)) = 0 := by
      linear_combination es - et
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hst.symm)
  have eab := slope a b hab ea eb
  have eac := slope a c hac ea ec
  have ev : v = (1+a^2+b^2+c^2+a*b+a*c+b*c)/2 := by
    have he : (b-c)*(2*v-(1+a^2+b^2+c^2+a*b+a*c+b*c)) = 0 := by
      linear_combination eab - eac
    have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hbc)
    linarith
  have eu : u = -((a+b)*(a+c)*(b+c))/2 := by
    rw [ev] at eab
    linear_combination eab / 2
  have er : r^2 = radiusSq a b c := by
    rw [eu, ev] at ea
    unfold radiusSq
    linear_combination -ea
  apply (sq_eq_sq₀ (by linarith [dist_nonneg (x := parabola a) (y := p)])
    (Real.sqrt_nonneg _)).mp
  exact er.trans (Real.sq_sqrt (radiusSq_pos a b c).le).symm

def radii (X : Finset Point) : Set ℝ :=
  {r : ℝ | ∃ T : Finset Point, T ⊆ X ∧ T.card = 3 ∧
    ∃ p : Point, ∀ z ∈ T, dist z p = r}

noncomputable def radiusValues (S : Finset ℝ) : Finset ℝ := by
  classical
  exact ((S ×ˢ (S ×ˢ S)).filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).image
    (fun t => Real.sqrt (radiusSq t.1 t.2.1 t.2.2))

/-- The frozen metric radius set equals the finite image of the algebraic formula. -/
theorem radii_parabola_eq (S : Finset ℝ) :
    radii (S.image parabola) = (radiusValues S : Set ℝ) := by
  classical
  ext r
  constructor
  · rintro ⟨T, hT, hcard, p, hr⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hT (by simp : x ∈ ({x, y, z} : Finset Point)))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hT (by simp : y ∈ ({parabola a, y, z} : Finset Point)))
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hT (by simp : z ∈ ({parabola a, parabola b, z} : Finset Point)))
    have hab : a ≠ b := fun he => hxy (congrArg parabola he)
    have hac : a ≠ c := fun he => hxz (congrArg parabola he)
    have hbc : b ≠ c := fun he => hyz (congrArg parabola he)
    apply Finset.mem_image.mpr
    refine ⟨(a, b, c), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, hab, hac, hbc⟩
    · exact (parabola_radius_unique a b c hab hac hbc p r
        (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))).symm
  · intro hr
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨ht, hab, hac, hbc⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, hb, hc⟩ := (by simpa only [Finset.mem_product] using ht :
      a ∈ S ∧ b ∈ S ∧ c ∈ S)
    refine ⟨{parabola a, parabola b, parabola c}, ?_, ?_, circumcenter a b c,
      parabola_circumcircle a b c⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
        · have he : z = parabola c := Finset.mem_singleton.mp hz
          exact Finset.mem_image.mpr ⟨c, hc, he.symm⟩
    · exact Finset.card_eq_three.mpr ⟨parabola a, parabola b, parabola c,
        parabola_injective.ne hab, parabola_injective.ne hac, parabola_injective.ne hbc, rfl⟩

theorem radii_parabola_finite (S : Finset ℝ) : (radii (S.image parabola)).Finite := by
  rw [radii_parabola_eq]
  exact (radiusValues S).finite_toSet

theorem radii_parabola_ncard (S : Finset ℝ) :
    (radii (S.image parabola)).ncard = (radiusValues S).card := by
  rw [radii_parabola_eq]
  exact Set.ncard_coe_finset _

private theorem nat_radiusSq (a b c : ℕ) :
    4 * radiusSq (a : ℝ) (b : ℝ) (c : ℝ) =
      ((pm831_factor a b * pm831_factor a c * pm831_factor b c : ℕ) : ℝ) := by
  unfold radiusSq pm831_factor
  push_cast
  ring

/-- The divisor fiber bound applies to actual Euclidean circumradii on integer parameters. -/
theorem integer_metric_radius_fiber (T : Finset (ℕ × ℕ × ℕ)) (a b c : ℕ)
    (hT : ∀ t ∈ T,
      dist (parabola (t.1 : ℝ)) (circumcenter (t.1 : ℝ) (t.2.1 : ℝ) (t.2.2 : ℝ)) =
        dist (parabola (a : ℝ)) (circumcenter (a : ℝ) (b : ℝ) (c : ℝ))) :
    T.card ≤ (pm831_factor a b * pm831_factor a c * pm831_factor b c).divisors.card ^ 2 := by
  apply pm831_factor_fiber
  intro t ht
  have hmetric := hT t ht
  rw [parabola_circumcircle _ _ _ _ (by simp),
    parabola_circumcircle _ _ _ _ (by simp)] at hmetric
  have hsquare := (Real.sqrt_inj (radiusSq_pos _ _ _).le (radiusSq_pos _ _ _).le).mp hmetric
  have hprod := congrArg (fun x : ℝ => 4 * x) hsquare
  rw [nat_radiusSq, nat_radiusSq] at hprod
  exact_mod_cast hprod

noncomputable def minRadiusCount (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset Point, X.card = n ∧ GenPos X ∧ (radii X).ncard = k}

/-- The constructed metric point set is an actual admissible input to the frozen infimum. -/
theorem minRadiusCount_le_parabola (S : Finset ℝ) (hS : ∀ a ∈ S, 0 < a) :
    minRadiusCount S.card ≤ (radiusValues S).card := by
  apply csInf_le' (s := {k : ℕ | ∃ X : Finset Point,
    X.card = S.card ∧ GenPos X ∧ (radii X).ncard = k})
  exact ⟨S.image parabola, Finset.card_image_of_injective _ parabola_injective,
    positive_parabola_genpos S hS, radii_parabola_ncard S⟩

#print axioms parabola_no_three
#print axioms parabola_no_four
#print axioms positive_parabola_genpos
#print axioms exists_genpos_card
#print axioms parabola_circumcircle
#print axioms parabola_radius_unique
#print axioms radii_parabola_eq
#print axioms radii_parabola_finite
#print axioms radii_parabola_ncard
#print axioms integer_metric_radius_fiber
#print axioms minRadiusCount_le_parabola

end PM831
