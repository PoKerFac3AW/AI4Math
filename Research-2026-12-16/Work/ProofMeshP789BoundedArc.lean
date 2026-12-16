import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PM789ExactArc

theorem exact_arc_iff_pair_modulus (B : Finset ℤ) (m : ℕ) (hm : 1 ≤ m)
    {a b : ℤ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
    (∃ θ α : ℝ, 0 < α ∧ (m : ℝ) * α < 1 ∧
      ∀ x ∈ B, Int.fract (θ * (x : ℝ)) = α) ↔
    (∃ u r : ℤ, 0 ≤ u ∧ u < b - a ∧ 0 < r ∧ (m : ℤ) * r < b - a ∧
      ∀ x ∈ B, (b - a) ∣ (u * x - r)) := by
  let q := b - a
  have hq : 0 < q := sub_pos.mpr hab
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmI : (1 : ℤ) ≤ m := by exact_mod_cast hm
  change _ ↔ ∃ u r : ℤ, 0 ≤ u ∧ u < q ∧ 0 < r ∧ (m : ℤ) * r < q ∧ _
  constructor
  · rintro ⟨θ, α, hα, hmα, hf⟩
    have hfloor (x : ℤ) (hx : x ∈ B) :
        θ * (x : ℝ) - (⌊θ * (x : ℝ)⌋ : ℝ) = α := hf x hx
    let u := ⌊θ * (b : ℝ)⌋ - ⌊θ * (a : ℝ)⌋
    have hu : (u : ℝ) = θ * (q : ℝ) := by
      unfold u q
      push_cast
      linarith [hfloor a ha, hfloor b hb, mul_sub θ (b : ℝ) (a : ℝ)]
    let r := u * a - q * ⌊θ * (a : ℝ)⌋
    have hr : (r : ℝ) = (q : ℝ) * α := by
      unfold r
      push_cast
      rw [hu, ← hfloor a ha]
      ring
    have hr0 : 0 < r := by
      exact_mod_cast (hr ▸ (mul_pos hqR hα : 0 < (q : ℝ) * α))
    have hmr : (m : ℤ) * r < q := by
      have h : (m : ℝ) * (r : ℝ) < (q : ℝ) := by
        rw [hr]
        nlinarith [mul_lt_mul_of_pos_left hmα hqR]
      exact_mod_cast h
    refine ⟨u % q, r, Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, hr0, hmr, ?_⟩
    intro x hx
    refine ⟨⌊θ * (x : ℝ)⌋ - (u / q) * x, ?_⟩
    have hraw : u * x - r = q * ⌊θ * (x : ℝ)⌋ := by
      have h : (u : ℝ) * (x : ℝ) - (r : ℝ) = (q : ℝ) * (⌊θ * (x : ℝ)⌋ : ℝ) := by
        rw [hu, hr, ← hfloor x hx]
        ring
      exact_mod_cast h
    have hmod := Int.emod_add_mul_ediv u q
    linear_combination hraw + x * hmod
  · rintro ⟨u, r, _, _, hr, hmr, hdiv⟩
    have hrq : r < q := (show r ≤ (m : ℤ) * r by nlinarith).trans_lt hmr
    let α := (r : ℝ) / (q : ℝ)
    have hα : 0 < α := div_pos (by exact_mod_cast hr) hqR
    have hα1 : α < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hrq)
    refine ⟨(u : ℝ) / (q : ℝ), α, hα, ?_, ?_⟩
    · dsimp [α]
      rw [← mul_div_assoc, div_lt_one hqR]
      exact_mod_cast hmr
    · intro x hx
      obtain ⟨k, hk⟩ := hdiv x hx
      have hkR : (u : ℝ) * (x : ℝ) - (r : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have he : (u : ℝ) / (q : ℝ) * (x : ℝ) = α + (k : ℝ) := by
        dsimp [α]
        field_simp
        linarith
      rw [he, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hα.le, hα1⟩

theorem exact_arc_pair_gap_gt {B : Finset ℤ} {m : ℕ} (hm : 1 ≤ m)
    {a b : ℤ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b)
    (h : ∃ θ α : ℝ, 0 < α ∧ (m : ℝ) * α < 1 ∧
      ∀ x ∈ B, Int.fract (θ * (x : ℝ)) = α) :
    (m : ℤ) < b - a := by
  obtain ⟨_, r, _, _, hr, hmr, _⟩ := (exact_arc_iff_pair_modulus B m hm ha hb hab).mp h
  exact (show (m : ℤ) ≤ (m : ℤ) * r by
    have hr1 : 1 ≤ r := by omega
    nlinarith).trans_lt hmr

theorem no_exact_arc_of_multiple_of_pair_gap {B : Finset ℤ} {m : ℕ} (hm : 1 ≤ m)
    {a b x : ℤ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b)
    (hx : x ∈ B) (hd : (b - a) ∣ x) :
    ¬ ∃ θ α : ℝ, 0 < α ∧ (m : ℝ) * α < 1 ∧
      ∀ y ∈ B, Int.fract (θ * (y : ℝ)) = α := by
  intro h
  obtain ⟨u, r, _, _, hr, hmr, hdiv⟩ := (exact_arc_iff_pair_modulus B m hm ha hb hab).mp h
  have hux : (b - a) ∣ u * x := dvd_mul_of_dvd_right hd u
  have hdr : (b - a) ∣ r := by
    simpa using dvd_sub hux (hdiv x hx)
  have hle : b - a ≤ r := Int.le_of_dvd hr hdr
  have hmI : (1 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem fits_arc_iff_pairwise (B : Finset ℤ) (hB : B.Nonempty) (m : ℕ) (θ : ℝ) :
    (∃ α δ : ℝ, 0 ≤ δ ∧ (m : ℝ) * δ < α ∧ (m : ℝ) * (α + δ) < 1 ∧
      ∀ x ∈ B, α ≤ Int.fract (θ * (x : ℝ)) ∧ Int.fract (θ * (x : ℝ)) ≤ α + δ) ↔
    ((∀ x ∈ B, (m : ℝ) * Int.fract (θ * (x : ℝ)) < 1) ∧
      ∀ x ∈ B, ∀ y ∈ B,
        (m : ℝ) * (Int.fract (θ * (y : ℝ)) - Int.fract (θ * (x : ℝ))) <
          Int.fract (θ * (x : ℝ))) := by
  let f : ℤ → ℝ := fun x => Int.fract (θ * (x : ℝ))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  change (∃ α δ : ℝ, 0 ≤ δ ∧ (m : ℝ) * δ < α ∧ (m : ℝ) * (α + δ) < 1 ∧
      ∀ x ∈ B, α ≤ f x ∧ f x ≤ α + δ) ↔
    (∀ x ∈ B, (m : ℝ) * f x < 1) ∧
      ∀ x ∈ B, ∀ y ∈ B, (m : ℝ) * (f y - f x) < f x
  constructor
  · rintro ⟨α, δ, _, hδ, hαδ, hf⟩
    constructor
    · intro x hx
      exact (mul_le_mul_of_nonneg_left (hf x hx).2 hm).trans_lt hαδ
    · intro x hx y hy
      have hdiff : f y - f x ≤ δ := by linarith [(hf x hx).1, (hf y hy).2]
      exact ((mul_le_mul_of_nonneg_left hdiff hm).trans_lt hδ).trans_le (hf x hx).1
  · rintro ⟨hcap, hpair⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image B f hB
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image B f hB
    have hend : f a + (f b - f a) = f b := by ring
    refine ⟨f a, f b - f a, sub_nonneg.mpr (hmin b hb), hpair a ha b hb, ?_, ?_⟩
    · simpa only [hend] using hcap b hb
    · intro x hx
      exact ⟨hmin x hx, by simpa only [hend] using hmax x hx⟩

end PM789ExactArc

namespace PM789RationalArc
open Filter

private def shell (B : Finset ℤ) (m : ℕ) (θ : ℝ) : Prop :=
  ∃ α δ : ℝ, 0 ≤ δ ∧ (m : ℝ)*δ < α ∧ (m : ℝ)*(α+δ) < 1 ∧
    ∀ x ∈ B, α ≤ Int.fract (θ*(x:ℝ)) ∧ Int.fract (θ*(x:ℝ)) ≤ α+δ

private theorem rat_fits_of_real_fits (B : Finset ℤ) (hB : B.Nonempty) (m : ℕ)
    {θ : ℝ} (h : shell B m θ) : ∃ t : ℚ, shell B m (t:ℝ) := by
  classical
  let g (x : ℤ) (t : ℝ) : ℝ := t*(x:ℝ) - (⌊θ*(x:ℝ)⌋ : ℝ)
  have hG (x : ℤ) : g x θ = Int.fract (θ*(x:ℝ)) := rfl
  have hCont (x : ℤ) : Continuous (g x) := by
    fun_prop
  change ∃ t : ℚ, _ 
  obtain ⟨hc,hp⟩ := (PM789ExactArc.fits_arc_iff_pairwise B hB m θ).mp h
  have hNearBounds : ∀ᶠ t : ℝ in nhds θ, ∀ x ∈ B, 0 < g x t ∧ g x t < 1 ∧
      (m:ℝ)*g x t<1 := by
    rw [Finset.eventually_all]
    intro x hx
    have hPos : 0 < g x θ := by simpa [hG] using hp x hx x hx
    have hlt : g x θ < 1 := by rw [hG]; exact Int.fract_lt_one _
    have hC : (m:ℝ)*g x θ < 1 := by simpa [hG] using hc x hx
    have hMul : Continuous (fun t => (m:ℝ)*g x t) := continuous_const.mul (hCont x)
    filter_upwards [ContinuousAt.eventually_lt continuousAt_const (hCont x).continuousAt hPos,
      ContinuousAt.eventually_lt (hCont x).continuousAt continuousAt_const hlt,
      ContinuousAt.eventually_lt hMul.continuousAt continuousAt_const hC] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have hNearPairs : ∀ᶠ t : ℝ in nhds θ, ∀ x ∈ B, ∀ y ∈ B,
      (m:ℝ)*(g y t-g x t)<g x t := by
    rw [Finset.eventually_all]
    intro x hx
    rw [Finset.eventually_all]
    intro y hy
    have hP : (m:ℝ)*(g y θ-g x θ)<g x θ := by simpa [hG] using hp x hx y hy
    have hMul : Continuous (fun t => (m:ℝ)*(g y t-g x t)) :=
      continuous_const.mul ((hCont y).sub (hCont x))
    exact ContinuousAt.eventually_lt hMul.continuousAt (hCont x).continuousAt hP
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff.mp (hNearBounds.and hNearPairs)
  obtain ⟨t,ht1,ht2⟩ := exists_rat_btwn (show θ-ε < θ+ε by linarith)
  have ht : dist (t:ℝ) θ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hb,hpair⟩ := hBall ht
  have hFrac (x : ℤ) (hx : x∈B) : Int.fract ((t:ℝ)*(x:ℝ)) = g x t := by
    have he : (t:ℝ)*(x:ℝ) = g x t + (⌊θ*(x:ℝ)⌋ : ℝ) := by dsimp [g]; ring
    rw [he,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(hb x hx).1.le,(hb x hx).2.1⟩
  refine ⟨t,(PM789ExactArc.fits_arc_iff_pairwise B hB m t).mpr ⟨?_,?_⟩⟩
  · intro x hx
    rw [hFrac x hx]
    exact (hb x hx).2.2
  · intro x hx y hy
    rw [hFrac x hx,hFrac y hy]
    exact hpair x hx y hy

private theorem fracQuotientRemainder {q : ℤ} (hq : 0 < q) (u x : ℤ) :
    Int.fract ((u:ℝ)/(q:ℝ)*(x:ℝ)) = (((u*x) % q : ℤ):ℝ)/(q:ℝ) := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have h0 : (0:ℝ) ≤ (((u*x) % q : ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg (u*x) hq.ne'
  have h1 : ((((u*x) % q : ℤ):ℝ)/(q:ℝ)) < 1 :=
    (div_lt_one hqR).mpr (by exact_mod_cast Int.emod_lt_of_pos (u*x) hq)
  have hsum : (((u*x) % q : ℤ):ℝ)+(q:ℝ)*(((u*x)/q:ℤ):ℝ) = (u:ℝ)*(x:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv (u*x) q
  have he : (u:ℝ)/(q:ℝ)*(x:ℝ) =
      (((u*x) % q : ℤ):ℝ)/(q:ℝ)+(((u*x)/q : ℤ):ℝ) := by
    field_simp
    linarith
  rw [he,Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg h0 hqR.le,h1⟩


private theorem quotientFitsIffCongruences (B : Finset ℤ) (hB : B.Nonempty) (m : ℕ)
    {q : ℤ} (hq : 0 < q) (u : ℤ) :
    shell B m ((u:ℝ)/(q:ℝ)) ↔
      (∀ x ∈ B, (m:ℤ)*((u*x) % q)<q) ∧
      ∀ x ∈ B, ∀ y ∈ B, (m:ℤ)*(((u*y) % q)-((u*x) % q))<((u*x) % q) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [shell, PM789ExactArc.fits_arc_iff_pairwise B hB]
  simp_rw [fracQuotientRemainder hq u, ← sub_div, ← mul_div_assoc, div_lt_one hqR,
    div_lt_div_iff_of_pos_right hqR]
  norm_cast

private theorem realArcIffCongruences (B : Finset ℤ) (hB : B.Nonempty) (m : ℕ) :
    (∃ θ : ℝ, shell B m θ) ↔
      ∃ u q : ℤ, 0<q ∧ (∀ x ∈ B, (m:ℤ)*((u*x) % q)<q) ∧
        ∀ x ∈ B, ∀ y ∈ B, (m:ℤ)*(((u*y) % q)-((u*x) % q))<((u*x) % q) := by
  constructor
  · rintro ⟨θ,hθ⟩
    obtain ⟨t,ht⟩ := rat_fits_of_real_fits B hB m hθ
    have hq : (0:ℤ) < (t.den:ℤ) := by exact_mod_cast t.den_pos
    rw [Rat.cast_def] at ht
    exact ⟨t.num,t.den,hq,(quotientFitsIffCongruences B hB m hq t.num).mp (by simpa using ht)⟩
  · rintro ⟨u,q,hq,h⟩
    exact ⟨_,(quotientFitsIffCongruences B hB m hq u).mpr h⟩

end PM789RationalArc



namespace PM789RationalArc

private theorem boundedStrictSystem (S : Finset (ℤ × ℤ)) (D : ℕ) (hD : 1 ≤ D)
    (hbound : ∀ p ∈ S, p.1.natAbs ≤ D) (t : ℝ)
    (ht : ∀ p ∈ S, (p.1 : ℝ) * t < p.2) :
    ∃ u q : ℤ, 0 < q ∧ q ≤ 2 * (D : ℤ) ∧
      ∀ p ∈ S, (p.1 : ℝ) * ((u : ℝ) / (q : ℝ)) < p.2 := by
  classical
  let S' := insert ((-1 : ℤ), 1 - ⌊t⌋) (insert ((1 : ℤ), ⌊t⌋ + 2) S)
  have ht' (p : ℤ × ℤ) (hp : p ∈ S') : (p.1 : ℝ) * t < p.2 := by
    dsimp only [S'] at hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · push_cast
      linarith [Int.floor_le t]
    · push_cast
      linarith [Int.lt_floor_add_one t]
    · exact ht p hp
  have hb' (p : ℤ × ℤ) (hp : p ∈ S') : p.1.natAbs ≤ D := by
    dsimp only [S'] at hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hD
    · exact hD
    · exact hbound p hp
  let L := S'.filter (fun p => p.1 < 0)
  let U := S'.filter (fun p => 0 < p.1)
  let value (p : ℤ × ℤ) : ℝ := (p.2 : ℝ) / (p.1 : ℝ)
  have hL : L.Nonempty := ⟨(-1, 1 - ⌊t⌋), by simp [L, S']⟩
  have hU : U.Nonempty := ⟨(1, ⌊t⌋ + 2), by simp [U, S']⟩
  obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image L value hL
  obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image U value hU
  obtain ⟨hlS, hlneg⟩ := Finset.mem_filter.mp hl
  obtain ⟨hvS, hvpos⟩ := Finset.mem_filter.mp hv
  have hln : (l.1 : ℝ) < 0 := by exact_mod_cast hlneg
  have hvp : (0 : ℝ) < v.1 := by exact_mod_cast hvpos
  have hlo : value l < t := (div_lt_iff_of_neg hln).mpr (by simpa [mul_comm] using ht' l hlS)
  have hhi : t < value v := (lt_div_iff₀ hvp).mpr (by simpa [mul_comm] using ht' v hvS)
  let q := -l.1 + v.1
  let u := -l.2 + v.2
  have hlp : 0 < -l.1 := neg_pos.mpr hlneg
  have hq : 0 < q := add_pos hlp hvpos
  have hld : -l.1 ≤ (D : ℤ) := by
    have h : (l.1.natAbs : ℤ) ≤ (D : ℤ) := by exact_mod_cast hb' l hlS
    rwa [← Int.natAbs_neg l.1, Int.natAbs_of_nonneg hlp.le] at h
  have hvd : v.1 ≤ (D : ℤ) := by
    have h : (v.1.natAbs : ℤ) ≤ (D : ℤ) := by exact_mod_cast hb' v hvS
    rwa [Int.natAbs_of_nonneg hvpos.le] at h
  have hqD : q ≤ 2 * (D : ℤ) := by dsimp only [q]; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hscaleL : (-(l.1 : ℝ)) * value l = -(l.2 : ℝ) := by
    dsimp [value]
    field_simp [hln.ne]
  have hscaleU : (v.1 : ℝ) * value v = (v.2 : ℝ) := by
    dsimp [value]
    field_simp [ne_of_gt hvp]
  have hmidlo : value l < (u : ℝ) / (q : ℝ) := by
    apply (lt_div_iff₀ hqR).mpr
    dsimp [q, u]
    push_cast
    nlinarith only [hscaleL, hscaleU, mul_lt_mul_of_pos_left (hlo.trans hhi) hvp]
  have hmidhi : (u : ℝ) / (q : ℝ) < value v := by
    apply (div_lt_iff₀ hqR).mpr
    dsimp [q, u]
    push_cast
    nlinarith only [hscaleL, hscaleU, mul_lt_mul_of_pos_left (hlo.trans hhi) (neg_pos.mpr hln)]
  refine ⟨u, q, hq, hqD, ?_⟩
  intro p hp
  have hp' : p ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  rcases lt_trichotomy p.1 0 with hn | hz | hp₁
  · have hnR : (p.1 : ℝ) < 0 := by exact_mod_cast hn
    have hb := (hlmax p (Finset.mem_filter.mpr ⟨hp', hn⟩)).trans_lt hmidlo
    have h := (div_lt_iff_of_neg hnR).mp hb
    simpa [mul_comm] using h
  · simpa [hz] using ht p hp
  · have hpR : (0 : ℝ) < p.1 := by exact_mod_cast hp₁
    have hb := hmidhi.trans_le (hvmin p (Finset.mem_filter.mpr ⟨hp', hp₁⟩))
    have h := (lt_div_iff₀ hpR).mp hb
    simpa [mul_comm] using h

/-- A fixed integer set admits a witness exactly when a bounded residue test succeeds. -/
theorem boundedArcIffCongruences (B : Finset ℤ) (hB : B.Nonempty) (m M : ℕ)
    (hm : 1 ≤ m) (hM : ∀ x ∈ B, x.natAbs ≤ M) :
    (∃ θ : ℝ, shell B m θ) ↔
      ∃ u q : ℤ, 0 < q ∧ q ≤ 2 * (((2 * m + 1) * M + 1 : ℕ) : ℤ) ∧
        0 ≤ u ∧ u < q ∧ (∀ x ∈ B, (m : ℤ) * ((u*x) % q)<q) ∧
        ∀ x ∈ B, ∀ y ∈ B, (m : ℤ) * (((u*y) % q)-((u*x) % q))<((u*x) % q) := by
  classical
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨hCap, hPair⟩ := (PM789ExactArc.fits_arc_iff_pairwise B hB m θ).mp hθ
    let k (x : ℤ) := ⌊θ * (x : ℝ)⌋
    let upper (x : ℤ) : ℤ × ℤ := ((m : ℤ) * x, 1 + (m : ℤ) * k x)
    let pair (p : ℤ × ℤ) : ℤ × ℤ :=
      ((m : ℤ) * p.2 - (m + 1 : ℤ) * p.1, (m : ℤ) * k p.2 - (m + 1 : ℤ) * k p.1)
    let S := B.image upper ∪ (B ×ˢ B).image pair
    let D := (2 * m + 1) * M + 1
    have huB (x : ℤ) (hx : x ∈ B) : upper x ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    have hpB (x y : ℤ) (hx : x ∈ B) (hy : y ∈ B) : pair (x,y) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx, hy⟩))
    have ht : ∀ p ∈ S, (p.1 : ℝ) * θ < p.2 := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        have h := hCap x hx
        change (m : ℝ) * (θ * (x : ℝ) - (k x : ℝ)) < 1 at h
        dsimp only [upper]
        push_cast
        nlinarith only [h]
      · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        have h := hPair x hx y hy
        change (m : ℝ) * ((θ * (y : ℝ) - (k y : ℝ)) -
          (θ * (x : ℝ) - (k x : ℝ))) < θ * (x : ℝ) - (k x : ℝ) at h
        dsimp only [pair]
        push_cast
        nlinarith only [h]
    have hb : ∀ p ∈ S, p.1.natAbs ≤ D := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        simpa [upper, Int.natAbs_mul] using
          ((Nat.mul_le_mul_left m (hM x hx)).trans
            (show m * M ≤ D by dsimp [D]; nlinarith))
      · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        dsimp only [pair]
        calc
          _ ≤ ((m : ℤ) * y).natAbs + ((m + 1 : ℤ) * x).natAbs := by
            simpa only [sub_eq_add_neg, Int.natAbs_neg] using
              (Int.natAbs_add_le ((m : ℤ) * y) (-((m + 1 : ℤ) * x)))
          _ ≤ D := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast, ← Int.natCast_succ]
            have h₁ := Nat.mul_le_mul_left m (hM y hy)
            have h₂ := Nat.mul_le_mul_left (m+1) (hM x hx)
            dsimp [D]
            nlinarith
    obtain ⟨u, q, hq, hqD, hu⟩ := boundedStrictSystem S D (by dsimp [D]; omega) hb θ ht
    let r := (u : ℝ) / (q : ℝ)
    let f (x : ℤ) := r * (x : ℝ) - (k x : ℝ)
    have hCap' (x : ℤ) (hx : x ∈ B) : (m : ℝ) * f x < 1 := by
      have h := hu (upper x) (huB x hx)
      dsimp only [upper] at h
      push_cast at h
      dsimp only [f, r]
      nlinarith only [h]
    have hPair' (x : ℤ) (hx : x ∈ B) (y : ℤ) (hy : y ∈ B) :
        (m : ℝ) * (f y - f x) < f x := by
      have h := hu (pair (x,y)) (hpB x y hx hy)
      dsimp only [pair] at h
      push_cast at h
      dsimp only [f, r]
      nlinarith only [h]
    have hFrac (x : ℤ) (hx : x ∈ B) : Int.fract (r * (x : ℝ)) = f x := by
      have hpos : 0 < f x := by simpa using hPair' x hx x hx
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hlt := (le_mul_of_one_le_left hpos.le hmR).trans_lt (hCap' x hx)
      rw [show r * (x : ℝ) = f x + (k x : ℝ) by dsimp [f]; ring, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
    have hf : shell B m r := (PM789ExactArc.fits_arc_iff_pairwise B hB m r).mpr
      ⟨fun x hx => by rw [hFrac x hx]; exact hCap' x hx,
        fun x hx y hy => by rw [hFrac x hx, hFrac y hy]; exact hPair' x hx y hy⟩
    obtain ⟨hc, hp⟩ := (quotientFitsIffCongruences B hB m hq u).mp hf
    have he (x : ℤ) : ((u % q) * x) % q = (u * x) % q := by
      rw [Int.mul_emod (u % q) x, Int.emod_emod, ← Int.mul_emod]
    exact ⟨u % q, q, hq, hqD, Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq,
      by simpa only [he] using hc, by simpa only [he] using hp⟩
  · rintro ⟨u, q, hq, _, _, _, hc, hp⟩
    exact ⟨_, (quotientFitsIffCongruences B hB m hq u).mpr ⟨hc,hp⟩⟩

end PM789RationalArc

#print axioms PM789RationalArc.boundedArcIffCongruences

namespace PM789RationalArc

def denominatorBound (m M : ℕ) : ℤ := 2 * (((2 * m + 1) * M + 1 : ℕ) : ℤ)

def arcBucket (A : Finset ℤ) (m : ℕ) (u q a : ℤ) : Finset ℤ :=
  A.filter fun x =>
    let lo := (u * a) % q
    let r := (u * x) % q
    lo ≤ r ∧ (m : ℤ) * r < q ∧ (m : ℤ) * (r - lo) < lo

def passingAnchors (A : Finset ℤ) (m M : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  (((Finset.Icc 0 (denominatorBound m M)) ×ˢ
      (Finset.Icc 1 (denominatorBound m M))) ×ˢ A).filter fun ((u, q), a) =>
    u < q ∧ m ≤ (arcBucket A m u q a).card

/-- A bounded fraction and a least-residue anchor suffice to test the geometric
conclusion for a specified finite input set, without enumerating its subsets. -/
theorem passingAnchors_nonempty_iff (A : Finset ℤ) (m M : ℕ)
    (hm : 1 ≤ m) (hM : ∀ x ∈ A, x.natAbs ≤ M) :
    (passingAnchors A m M).Nonempty ↔
      ∃ B ⊆ A, B.card = m ∧ ∃ θ α δ : ℝ,
        0 ≤ δ ∧ (m : ℝ) * δ < α ∧ (m : ℝ) * (α + δ) < 1 ∧
          ∀ x ∈ B, α ≤ Int.fract (θ * (x : ℝ)) ∧ Int.fract (θ * (x : ℝ)) ≤ α + δ := by
  constructor
  · rintro ⟨⟨⟨u, q⟩, a⟩, h⟩
    obtain ⟨hmem, huq, hsize⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, _⟩ := Finset.mem_product.mp hmem
    obtain ⟨hu, hq⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hqD⟩ := Finset.mem_Icc.mp hq
    have hqpos : 0 < q := lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hq1
    obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq hsize
    have hBA : B ⊆ A := hB.trans (Finset.filter_subset _ _)
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨B, hBA, hcard, (boundedArcIffCongruences B hne m M hm
      (fun x hx => hM x (hBA hx))).mpr ⟨u, q, hqpos, hqD,
        (Finset.mem_Icc.mp hu).1, huq, ?_, ?_⟩⟩
    · intro x hx
      exact (Finset.mem_filter.mp (hB hx)).2.2.1
    · intro x hx y hy
      have hxlo : (u * a) % q ≤ (u * x) % q := (Finset.mem_filter.mp (hB hx)).2.1
      have hyspan : (m : ℤ) * ((u * y) % q - (u * a) % q) < (u * a) % q :=
        (Finset.mem_filter.mp (hB hy)).2.2.2
      calc
        (m : ℤ) * ((u * y) % q - (u * x) % q) ≤
            (m : ℤ) * ((u * y) % q - (u * a) % q) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hxlo _) (Int.natCast_nonneg m)
        _ < (u * a) % q := hyspan
        _ ≤ (u * x) % q := hxlo
  · rintro ⟨B, hBA, hcard, hArc⟩
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, q, hq0, hqD, hu0, huq, hcap, hpair⟩ :=
      (boundedArcIffCongruences B hne m M hm (fun x hx => hM x (hBA hx))).mp hArc
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image B (fun x => (u * x) % q) hne
    have hsub : B ⊆ arcBucket A m u q a := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hBA hx, hmin x hx, hcap x hx, hpair a ha x hx⟩
    have huD : u ≤ denominatorBound m M := huq.le.trans hqD
    have hq1 : 1 ≤ q := by omega
    refine ⟨((u, q), a), Finset.mem_filter.mpr ⟨?_, huq, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu0, huD⟩, Finset.mem_Icc.mpr ⟨hq1, hqD⟩⟩, hBA ha⟩
    · exact hcard.ge.trans (Finset.card_le_card hsub)

end PM789RationalArc

#print axioms PM789RationalArc.passingAnchors_nonempty_iff
