import Mathlib
noncomputable section

open Complex Real Finset MeasureTheory Filter
open scoped Topology Matrix ArithmeticFunction.Moebius Classical InnerProductSpace
namespace AnalyticNumberTheory.SieveMethods

/-! ### Additive Character and Distance to the Nearest Integer -/

section AdditiveCharacterAndSpacing

/-- Standard additive character `e(α) = exp(2πi α)` on `ℝ`. -/
def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * α * Complex.I)

/-- Periodicity `e (α + 1) = e α`. -/
@[simp]
theorem e_add_one (α : ℝ) : e (α + 1) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Integer-shift invariance `e (α + k) = e α` for `k : ℤ`. -/
@[simp]
theorem e_add_int (α : ℝ) (k : ℤ) : e (α + k) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + k : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e 0 = 1`. -/
@[simp]
theorem e_zero : e 0 = 1 := by
  simp [e]

/-- `e (α + β) = e α * e β`. -/
theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e (-α) = star (e α)`. -/
theorem e_neg (α : ℝ) : e (-α) = star (e α) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `e (-α) = (e α)⁻¹`. -/
theorem e_neg_eq_inv (α : ℝ) : e (-α) = (e α)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Every value of `e α` has norm `1`. -/
@[simp]
theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * Real.pi * (α : ℂ) * Complex.I = (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

/-- `e α * star (e α) = 1`. -/
@[simp]
theorem e_mul_star_e (α : ℝ) : e α * star (e α) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

/-- Derivative of `t ↦ e (c * t)` is `2πi c * e (c * t)`. -/
theorem hasDerivAt_e_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ => e (c * u)) ((2 * Real.pi * c * Complex.I) * e (c * t)) t := by
  unfold e
  have hlin : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * ((c * u : ℝ) : ℂ) * Complex.I)
      (2 * Real.pi * c * Complex.I) t := by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (2 * (Real.pi : ℂ) * (c : ℂ) * Complex.I) * (u : ℂ))
        (2 * (Real.pi : ℂ) * (c : ℂ) * Complex.I) t := by
      simpa using h1.const_mul (2 * (Real.pi : ℂ) * (c : ℂ) * Complex.I)
    have hfun : (fun u : ℝ => (2 * (Real.pi : ℂ) * (c : ℂ) * Complex.I) * (u : ℂ)) =
        fun u : ℝ => 2 * (Real.pi : ℂ) * ((c * u : ℝ) : ℂ) * Complex.I := by
      ext u
      push_cast
      ring
    rw [hfun] at h2
    exact h2
  have hexp := (Complex.hasDerivAt_exp _).scomp t hlin
  refine hexp.congr_deriv ?_
  simp only [smul_eq_mul]

/-- Orthogonality of `e (m * u)` on `[0, 1]` for `m : ℤ`. -/
theorem integral_e_int_mul (m : ℤ) :
    ∫ u in (0 : ℝ)..1, e (m * u) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm0 : (2 * Real.pi * (m : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, hm, Complex.I_ne_zero]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => e (m * t) / (2 * Real.pi * (m : ℂ) * Complex.I))
          (e (m * u)) u := by
      intro u _
      have h := (hasDerivAt_e_mul (m : ℝ) u).div_const (2 * Real.pi * (m : ℂ) * Complex.I)
      refine h.congr_deriv ?_
      push_cast
      field_simp [hm0]
    have hint : IntervalIntegrable (fun u : ℝ => e (m * u)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold e
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have h1 : e ((m : ℝ) * 1) = 1 := by
      rw [mul_one, show (m : ℝ) = 0 + (m : ℝ) by ring, e_add_int, e_zero]
    have h0 : e ((m : ℝ) * 0) = 1 := by simp
    rw [h1, h0, sub_self]

/-- Period-`1` translation invariance of interval integrals of length `1`. -/
theorem integral_add_one_eq_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Function.Periodic f 1) (a : ℝ) :
    ∫ u in a..(a + 1), f u = ∫ u in (0 : ℝ)..1, f u := by
  simpa using hf.intervalIntegral_add_eq a 0

/-- Distance from a real number `α` to the nearest integer: `‖α‖ = |α - round α|`. -/
def distToInt (α : ℝ) : ℝ :=
  |α - round α|

/-- `distToInt α` is nonnegative. -/
theorem distToInt_nonneg (α : ℝ) : 0 ≤ distToInt α :=
  abs_nonneg _

/-- `distToInt α ≤ 1 / 2` for all `α : ℝ`. -/
theorem distToInt_le_half (α : ℝ) : distToInt α ≤ 1 / 2 :=
  abs_sub_round α

/-- `distToInt α` is at most `|α - k|` for every integer `k`. -/
theorem distToInt_le_abs_sub (α : ℝ) (k : ℤ) : distToInt α ≤ |α - k| :=
  round_le α k

/-- `distToInt α = |α|` whenever `|α| ≤ 1 / 2`. -/
theorem distToInt_eq_abs_of_abs_le_half {α : ℝ} (hα : |α| ≤ 1 / 2) :
    distToInt α = |α| := by
  have h1 : distToInt α ≤ |α| := by simpa using distToInt_le_abs_sub α 0
  have h2 : |α| ≤ distToInt α := by
    rcases eq_or_ne (round α) 0 with hr | hr
    · simp [distToInt, hr]
    · have hge1 : (1 : ℝ) ≤ |(round α : ℝ)| := by exact_mod_cast Int.one_le_abs hr
      have htri : (1 : ℝ) ≤ |α| + |α - round α| := by
        calc
          (1 : ℝ) ≤ |(round α : ℝ)| := hge1
          _ = |α - (α - round α)| := by ring_nf
          _ ≤ |α| + |α - round α| := abs_sub _ _
      change |α| ≤ |α - round α|
      linarith
  exact le_antisymm h1 h2

/-- `distToInt` is symmetric: `distToInt (-α) = distToInt α`. -/
theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  refine le_antisymm ?_ ?_
  · calc
      distToInt (-α) ≤ |-α - ((-round α : ℤ) : ℝ)| := distToInt_le_abs_sub (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = distToInt α := abs_neg _
  · calc
      distToInt α ≤ |α - ((-round (-α) : ℤ) : ℝ)| := distToInt_le_abs_sub α (-round (-α))
      _ = |-((-α) - round (-α))| := by push_cast; ring_nf
      _ = distToInt (-α) := abs_neg _

/-- `distToInt` is periodic of period `1` (invariant under integer shifts). -/
@[simp]
theorem distToInt_add_intCast (α : ℝ) (k : ℤ) : distToInt (α + k) = distToInt α := by
  refine le_antisymm ?_ ?_
  · calc
      distToInt (α + k) ≤ |(α + k) - ((round α + k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub (α + k) (round α + k)
      _ = |α - round α| := by push_cast; ring_nf
      _ = distToInt α := rfl
  · calc
      distToInt α ≤ |α - ((round (α + k) - k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub α (round (α + k) - k)
      _ = |(α + k) - round (α + k)| := by push_cast; ring_nf
      _ = distToInt (α + k) := rfl

/-- Triangle inequality for `distToInt`. -/
theorem distToInt_add_le (α β : ℝ) : distToInt (α + β) ≤ distToInt α + distToInt β := by
  calc
    distToInt (α + β) ≤ |(α + β) - ((round α + round β : ℤ) : ℝ)| :=
      distToInt_le_abs_sub (α + β) (round α + round β)
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _
    _ = distToInt α + distToInt β := rfl

/-- `distToInt α = 0` if and only if `α` is an integer. -/
theorem distToInt_eq_zero_iff (α : ℝ) : distToInt α = 0 ↔ ∃ k : ℤ, α = k := by
  constructor
  · intro h
    refine ⟨round α, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨k, rfl⟩
    exact le_antisymm (by simpa using distToInt_le_abs_sub (k : ℝ) k) (distToInt_nonneg _)

/-- Predicate expressing that a finite family `α : κ → ℝ` indexed by `J : Finset κ` is
`δ`-well-spaced modulo `1` (with `0 < δ ≤ 1`). -/
def WellSpacedModOne {κ : Type*} (J : Finset κ) (α : κ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ r ∈ J, ∀ s ∈ J, r ≠ s → δ ≤ distToInt (α r - α s)

/-- If `J` has at least `2` elements and `α` is `δ`-well-spaced mod `1`, then `δ ≤ 1 / 2`. -/
theorem WellSpacedModOne.le_half_of_two_le {κ : Type*} {J : Finset κ} {α : κ → ℝ} {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (hJ : 2 ≤ J.card) : δ ≤ 1 / 2 := by
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  exact (hws.2.2 r hr s hs hrs).trans (distToInt_le_half _)

/-- Any family satisfying `0 < δ ≤ 1/2` and `δ ≤ distToInt (α r - α s)` is `WellSpacedModOne`. -/
theorem wellSpacedModOne_of_le_half {κ : Type*} {J : Finset κ} {α : κ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hsp : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → δ ≤ distToInt (α r - α s)) :
    WellSpacedModOne J α δ :=
  ⟨hδ0, hδh.trans (by norm_num), hsp⟩

/-- Trigonometric polynomial `S(α) = ∑_{M < n ≤ M + N} a_n e(α n)`. -/
def trigPoly (a : ℕ → ℂ) (M N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + N), a n * e (α * n)

end AdditiveCharacterAndSpacing

/-! ### Gallagher's Sobolev Inequality and Fourier-Band Large Sieve -/

section GallagherSobolev

private theorem intervalIntegrable_finset_sum_local {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum_local {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b :=
      intervalIntegrable_finset_sum_local fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem integral_mul_sub_deriv_eq {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) (c : ℝ) :
    ∫ u in a..b, ((u - c : ℝ) : ℂ) * f' u =
      ((b - c : ℝ) : ℂ) * f b - ((a - c : ℝ) : ℂ) * f a - ∫ u in a..b, f u := by
  let G : ℝ → ℂ := fun u => ((u - c : ℝ) : ℂ) * f u
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hG_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt G (f u + ((u - c : ℝ) : ℂ) * f' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hlin : HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ)) 1 u := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa using h1.sub_const (c : ℂ)
    have hmul := hlin.mul (hdiff u hu)
    refine hmul.congr_deriv ?_
    ring
  have hG'_cont : ContinuousOn (fun u => f u + ((u - c : ℝ) : ℂ) * f' u) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hf_cont.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul hf'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG'_cont.intervalIntegrable
  have hint1 : IntervalIntegrable f volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have hint2 : IntervalIntegrable (fun u => ((u - c : ℝ) : ℂ) * f' u) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul hf'_cont
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  dsimp [G] at hftc
  linear_combination hftc

/-- Gallagher's Sobolev identity on `[a, b]` (`a < b`) for `x ∈ [a, b]`:
`f x = (b - a)⁻¹ * ∫_a^b f(u) du + ∫_x^b ((u - b)/(b - a)) f'(u) du + ∫_a^x ((u - a)/(b - a)) f'(u) du`. -/
theorem sobolev_identity_interval {f f' : ℝ → ℂ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    f x = (((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u) +
      (∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u) +
      (∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u) := by
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  have h1 := integral_mul_sub_deriv_eq hxb
    (fun t ht => hdiff t ⟨hax.trans ht.1, ht.2⟩)
    (hf'_cont.mono (Set.Icc_subset_Icc_left hax)) b
  have h2 := integral_mul_sub_deriv_eq hax
    (fun t ht => hdiff t ⟨ht.1, ht.2.trans hxb⟩)
    (hf'_cont.mono (Set.Icc_subset_Icc_right hxb)) a
  have hf_int_ax : IntervalIntegrable f volume a x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hax]
    exact fun t ht => (hdiff t ⟨ht.1, ht.2.trans hxb⟩).continuousAt.continuousWithinAt
  have hf_int_xb : IntervalIntegrable f volume x b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hxb]
    exact fun t ht => (hdiff t ⟨hax.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int_ax hf_int_xb
  have hr1 : ∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u =
      (((b - a)⁻¹ : ℝ) : ℂ) * ∫ u in x..b, ((u - b : ℝ) : ℂ) * f' u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast
    ring
  have hr2 : ∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u =
      (((b - a)⁻¹ : ℝ) : ℂ) * ∫ u in a..x, ((u - a : ℝ) : ℂ) * f' u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast
    ring
  rw [hr1, hr2, h1, h2]
  have hinv : ((b - a : ℝ) : ℂ) * (((b - a)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_pos.mpr hab).ne', Complex.ofReal_one]
  apply mul_left_cancel₀ hba
  calc
    ((b - a : ℝ) : ℂ) * f x
        = (∫ u in a..x, f u) + (∫ u in x..b, f u) +
            (-((x - b : ℝ) : ℂ) * f x - ∫ u in x..b, f u) +
            (((x - a : ℝ) : ℂ) * f x - ∫ u in a..x, f u) := by
          push_cast; ring
    _ = (∫ u in a..b, f u) +
            (((b - b : ℝ) : ℂ) * f b - ((x - b : ℝ) : ℂ) * f x - ∫ u in x..b, f u) +
            (((x - a : ℝ) : ℂ) * f x - ((a - a : ℝ) : ℂ) * f a - ∫ u in a..x, f u) := by
          rw [hsplit]
          simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_sub, sub_zero]
          push_cast; ring
    _ = ((b - a : ℝ) : ℂ) *
          ((((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u) +
            (((b - a)⁻¹ : ℝ) : ℂ) *
              (((b - b : ℝ) : ℂ) * f b - ((x - b : ℝ) : ℂ) * f x - ∫ u in x..b, f u) +
            (((b - a)⁻¹ : ℝ) : ℂ) *
              (((x - a : ℝ) : ℂ) * f x - ((a - a : ℝ) : ℂ) * f a - ∫ u in a..x, f u)) := by
          rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hinv, one_mul,
            one_mul, one_mul]

/-- Gallagher's pointwise Sobolev inequality on `[a, b]` (`a < b`):
for `x ∈ [a, b]`, `‖f x‖ ≤ (b - a)⁻¹ * ∫_a^b ‖f(u)‖ du + ∫_a^b ‖f'(u)‖ du`. -/
theorem gallagher_sobolev_pointwise {f f' : ℝ → ℂ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    ‖f x‖ ≤ (b - a)⁻¹ * (∫ u in a..b, ‖f u‖) + ∫ u in a..b, ‖f' u‖ := by
  have hid := sobolev_identity_interval hab hx hdiff hf'_cont
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hint_f'1 : IntervalIntegrable (fun u => ‖f' u‖) volume a x :=
    (ContinuousOn.norm (hf'_cont.mono (Set.Icc_subset_Icc_right hxb))).intervalIntegrable_of_Icc hax
  have hint_f'2 : IntervalIntegrable (fun u => ‖f' u‖) volume x b :=
    (ContinuousOn.norm (hf'_cont.mono (Set.Icc_subset_Icc_left hax))).intervalIntegrable_of_Icc hxb
  have h1 : ‖(((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u)‖ ≤
      (b - a)⁻¹ * (∫ u in a..b, ‖f u‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hab.le) (inv_nonneg.mpr hba_pos.le)
  have h2 : ‖∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u‖ ≤ ∫ u in x..b, ‖f' u‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hxb).trans ?_
    refine intervalIntegral.integral_mono_on hxb ?_ hint_f'2 fun u hu => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxb]
      exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn.mul
        (hf'_cont.mono (Set.Icc_subset_Icc_left hax))).norm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hba_pos]
      have hle1 : |u - b| / (b - a) ≤ 1 := by
        rw [div_le_one hba_pos, abs_sub_le_iff]
        exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      simpa using mul_le_mul_of_nonneg_right hle1 (norm_nonneg (f' u))
  have h3 : ‖∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u‖ ≤ ∫ u in a..x, ‖f' u‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hax).trans ?_
    refine intervalIntegral.integral_mono_on hax ?_ hint_f'1 fun u hu => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hax]
      exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn.mul
        (hf'_cont.mono (Set.Icc_subset_Icc_right hxb))).norm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hba_pos]
      have hle1 : |u - a| / (b - a) ≤ 1 := by
        rw [div_le_one hba_pos, abs_sub_le_iff]
        exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      simpa using mul_le_mul_of_nonneg_right hle1 (norm_nonneg (f' u))
  have hsum_f' : (∫ u in a..x, ‖f' u‖) + ∫ u in x..b, ‖f' u‖ = ∫ u in a..b, ‖f' u‖ :=
    intervalIntegral.integral_add_adjacent_intervals hint_f'1 hint_f'2
  have htri : ‖f x‖ ≤
      ‖(((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u)‖ +
        ‖∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u‖ +
        ‖∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u‖ := by
    rw [hid]
    have htri1 := norm_add_le
      ((((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u) +
        ∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u)
      (∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u)
    have htri2 := norm_add_le
      ((((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u))
      (∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u)
    linarith
  linarith [htri, h1, h2, h3, hsum_f']

/-- Gallagher's midpoint Sobolev inequality on `[a, b]` (`a < b`):
`‖f ((a + b) / 2)‖ ≤ (b - a)⁻¹ * ∫_a^b ‖f(u)‖ du + (1 / 2) * ∫_a^b ‖f'(u)‖ du`. -/
theorem gallagher_sobolev_midpoint {f f' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    ‖f ((a + b) / 2)‖ ≤ (b - a)⁻¹ * (∫ u in a..b, ‖f u‖) + (1 / 2) * ∫ u in a..b, ‖f' u‖ := by
  let x : ℝ := (a + b) / 2
  have hax : a ≤ x := by dsimp [x]; linarith
  have hxb : x ≤ b := by dsimp [x]; linarith
  have hx : x ∈ Set.Icc a b := ⟨hax, hxb⟩
  have hid := sobolev_identity_interval hab hx hdiff hf'_cont
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hint_f'1 : IntervalIntegrable (fun u => (1 / 2 : ℝ) * ‖f' u‖) volume a x :=
    ((ContinuousOn.norm (hf'_cont.mono (Set.Icc_subset_Icc_right hxb))).const_mul (1 / 2)).intervalIntegrable_of_Icc hax
  have hint_f'2 : IntervalIntegrable (fun u => (1 / 2 : ℝ) * ‖f' u‖) volume x b :=
    ((ContinuousOn.norm (hf'_cont.mono (Set.Icc_subset_Icc_left hax))).const_mul (1 / 2)).intervalIntegrable_of_Icc hxb
  have h1 : ‖(((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u)‖ ≤
      (b - a)⁻¹ * (∫ u in a..b, ‖f u‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hab.le) (inv_nonneg.mpr hba_pos.le)
  have h2 : ‖∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u‖ ≤
      ∫ u in x..b, (1 / 2 : ℝ) * ‖f' u‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hxb).trans ?_
    refine intervalIntegral.integral_mono_on hxb ?_ hint_f'2 fun u hu => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxb]
      exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn.mul
        (hf'_cont.mono (Set.Icc_subset_Icc_left hax))).norm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hba_pos]
      have hle : |u - b| / (b - a) ≤ 1 / 2 := by
        rw [div_le_iff₀ hba_pos, abs_sub_le_iff]
        have hu1 : x ≤ u := hu.1
        have hu2 : u ≤ b := hu.2
        constructor <;> dsimp [x] at hu1 <;> linarith
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg (f' u))
  have h3 : ‖∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u‖ ≤
      ∫ u in a..x, (1 / 2 : ℝ) * ‖f' u‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hax).trans ?_
    refine intervalIntegral.integral_mono_on hax ?_ hint_f'1 fun u hu => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hax]
      exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn.mul
        (hf'_cont.mono (Set.Icc_subset_Icc_right hxb))).norm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hba_pos]
      have hle : |u - a| / (b - a) ≤ 1 / 2 := by
        rw [div_le_iff₀ hba_pos, abs_sub_le_iff]
        have hu1 : a ≤ u := hu.1
        have hu2 : u ≤ x := hu.2
        constructor <;> dsimp [x] at hu2 <;> linarith
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg (f' u))
  have hsum_f' : (∫ u in a..x, (1 / 2 : ℝ) * ‖f' u‖) + ∫ u in x..b, (1 / 2 : ℝ) * ‖f' u‖ =
      (1 / 2 : ℝ) * ∫ u in a..b, ‖f' u‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_f'1 hint_f'2,
      intervalIntegral.integral_const_mul]
  have htri : ‖f x‖ ≤
      ‖(((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u)‖ +
        ‖∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u‖ +
        ‖∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u‖ := by
    rw [hid]
    have htri1 := norm_add_le
      ((((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u) +
        ∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u)
      (∫ u in a..x, (((u - a) / (b - a) : ℝ) : ℂ) * f' u)
    have htri2 := norm_add_le
      ((((b - a)⁻¹ : ℝ) : ℂ) * (∫ u in a..b, f u))
      (∫ u in x..b, (((u - b) / (b - a) : ℝ) : ℂ) * f' u)
    linarith
  linarith [htri, h1, h2, h3, hsum_f']

/-- Centered version of Gallagher's `L²` Sobolev inequality (`δ > 0`):
`‖f x‖ ^ 2 ≤ δ⁻¹ * ∫_{x - δ/2}^{x + δ/2} ‖f(u)‖^2 du + ∫_{x - δ/2}^{x + δ/2} ‖f(u)‖ * ‖f'(u)‖ du`. -/
theorem gallagher_sobolev_sq_midpoint {f f' : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hdiff : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (x - δ / 2) (x + δ / 2))) :
    ‖f x‖ ^ 2 ≤ δ⁻¹ * (∫ u in (x - δ / 2)..(x + δ / 2), ‖f u‖ ^ 2) +
      ∫ u in (x - δ / 2)..(x + δ / 2), ‖f u‖ * ‖f' u‖ := by
  let a := x - δ / 2
  let b := x + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hmid : (a + b) / 2 = x := by dsimp [a, b]; ring
  have hba : b - a = δ := by dsimp [a, b]; ring
  let g : ℝ → ℂ := fun u => ((‖f u‖ ^ 2 : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun u => ((2 * (star (f u) * f' u).re : ℝ) : ℂ)
  have hg_diff : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := by
    intro t ht
    have hft := hdiff t ht
    have hstar : HasDerivAt (fun u => star (f u)) (star (f' t)) t := hft.star
    have hprod : HasDerivAt (fun u => star (f u) * f u)
        (star (f' t) * f t + star (f t) * f' t) t := hstar.mul hft
    have hre : HasDerivAt (fun u => (star (f u) * f u).re)
        (star (f' t) * f t + star (f t) * f' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    have hfun : (fun u => (‖f u‖ ^ 2 : ℝ)) = fun u => (star (f u) * f u).re := by
      ext u
      have h : star (f u) * f u = ((‖f u‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h, Complex.ofReal_re]
    have hderiv_val : (star (f' t) * f t + star (f t) * f' t).re =
        2 * (star (f t) * f' t).re := by
      have hconj : star (f' t) * f t = star (star (f t) * f' t) := by
        simp [mul_comm]
      rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [← hfun, hderiv_val] at hre
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
    have hre_cont : ContinuousOn (fun u => 2 * (star (f u) * f' u).re) (Set.Icc a b) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((continuous_star.comp_continuousOn hf_cont).mul hf'_cont))
    exact Complex.continuous_ofReal.comp_continuousOn hre_cont
  have hmid_ineq := gallagher_sobolev_midpoint hab hg_diff hg'_cont
  rw [hmid, hba] at hmid_ineq
  have hnorm_g : ∀ u, ‖g u‖ = ‖f u‖ ^ 2 := fun u => by
    dsimp [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_g' : ∀ u, ‖g' u‖ ≤ 2 * (‖f u‖ * ‖f' u‖) := fun u => by
    dsimp [g']
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    calc
      2 * |(star (f u) * f' u).re| ≤ 2 * ‖star (f u) * f' u‖ := by
        gcongr; exact Complex.abs_re_le_norm _
      _ = 2 * (‖f u‖ * ‖f' u‖) := by rw [norm_mul, norm_star]
  rw [hnorm_g] at hmid_ineq
  simp_rw [hnorm_g] at hmid_ineq
  have hint_g' : IntervalIntegrable (fun u => ‖g' u‖) volume a b :=
    (ContinuousOn.norm hg'_cont).intervalIntegrable_of_Icc hab.le
  have hint_ff' : IntervalIntegrable (fun u => 2 * (‖f u‖ * ‖f' u‖)) volume a b :=
    ((hf_cont.norm.mul hf'_cont.norm).const_mul 2).intervalIntegrable_of_Icc hab.le
  have hint_mono : ∫ u in a..b, ‖g' u‖ ≤ 2 * ∫ u in a..b, ‖f u‖ * ‖f' u‖ := by
    calc
      ∫ u in a..b, ‖g' u‖ ≤ ∫ u in a..b, 2 * (‖f u‖ * ‖f' u‖) :=
        intervalIntegral.integral_mono_on hab.le hint_g' hint_ff' fun u _ => hnorm_g' u
      _ = 2 * ∫ u in a..b, ‖f u‖ * ‖f' u‖ := intervalIntegral.integral_const_mul _ _
  calc
    ‖f x‖ ^ 2 ≤ δ⁻¹ * (∫ u in a..b, ‖f u‖ ^ 2) + (1 / 2) * ∫ u in a..b, ‖g' u‖ := hmid_ineq
    _ ≤ δ⁻¹ * (∫ u in a..b, ‖f u‖ ^ 2) + (1 / 2) * (2 * ∫ u in a..b, ‖f u‖ * ‖f' u‖) := by
        gcongr
    _ = δ⁻¹ * (∫ u in a..b, ‖f u‖ ^ 2) + ∫ u in a..b, ‖f u‖ * ‖f' u‖ := by ring

private theorem continuous_distToInt_sub (x : ℝ) :
    Continuous fun u : ℝ => distToInt (u - x) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds u hε] with v hv
  have hv' : |v - u| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hv
  change |distToInt (v - x) - distToInt (u - x)| < ε
  have h1 : distToInt (v - x) ≤ distToInt (u - x) + |v - u| := by
    have hsub : v - x = (u - x) + (v - u) := by ring
    calc
      distToInt (v - x) ≤ distToInt (u - x) + distToInt (v - u) := by
        rw [hsub]; exact distToInt_add_le _ _
      _ ≤ distToInt (u - x) + |v - u| := by
        gcongr; simpa using distToInt_le_abs_sub (v - u) 0
  have h2 : distToInt (u - x) ≤ distToInt (v - x) + |v - u| := by
    have hsub : u - x = (v - x) + (u - v) := by ring
    calc
      distToInt (u - x) ≤ distToInt (v - x) + distToInt (u - v) := by
        rw [hsub]; exact distToInt_add_le _ _
      _ ≤ distToInt (v - x) + |u - v| := by
        gcongr; simpa using distToInt_le_abs_sub (u - v) 0
      _ = distToInt (v - x) + |v - u| := by rw [abs_sub_comm]
  rw [abs_sub_lt_iff]
  exact ⟨by linarith [hv', h1], by linarith [hv', h2]⟩

private theorem integral_periodic_indicator_distToInt_lt {F : ℝ → ℝ}
    (hF_per : Function.Periodic F 1) (hF_int : IntervalIntegrable F volume 0 1)
    {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u in (x - δ / 2)..(x + δ / 2), F u =
      ∫ u in (0 : ℝ)..1, Set.indicator {u : ℝ | distToInt (u - x) < δ / 2} F u := by
  let S := {u : ℝ | distToInt (u - x) < δ / 2}
  let g : ℝ → ℝ := S.indicator F
  have hS_per : ∀ u, u + 1 ∈ S ↔ u ∈ S := by
    intro u
    simp only [S, Set.mem_ofPred_eq]
    have h : (u + 1) - x = (u - x) + (1 : ℤ) := by push_cast; ring
    rw [h, distToInt_add_intCast]
  have hg_per : Function.Periodic g 1 := by
    intro u
    by_cases hu : u ∈ S
    · have hu1 : u + 1 ∈ S := (hS_per u).mpr hu
      simp [g, hu, hu1, hF_per u]
    · have hu1 : u + 1 ∉ S := fun h => hu ((hS_per u).mp h)
      simp [g, hu, hu1]
  have ha_le : x - 1 / 2 ≤ x - δ / 2 := by linarith
  have hb_le : x + δ / 2 ≤ x + 1 / 2 := by linarith
  have hmid_le : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hF_int_full : IntervalIntegrable F volume (x - 1 / 2) (x + 1 / 2) :=
    hF_per.intervalIntegrable₀ one_ne_zero hF_int (x - 1 / 2) (x + 1 / 2)
  have hS_meas : MeasurableSet S :=
    (isOpen_Iio : IsOpen (Set.Iio (δ / 2))).measurableSet.preimage (continuous_distToInt_sub x).measurable
  have hg_int_full : IntervalIntegrable g volume (x - 1 / 2) (x + 1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hF_int_full ⊢
    exact hF_int_full.indicator hS_meas
  have hg_1 : IntervalIntegrable g volume (x - 1 / 2) (x - δ / 2) :=
    hg_int_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha_le, by linarith⟩)))
  have hg_2 : IntervalIntegrable g volume (x - δ / 2) (x + δ / 2) :=
    hg_int_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha_le, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_le⟩)))
  have hg_3 : IntervalIntegrable g volume (x + δ / 2) (x + 1 / 2) :=
    hg_int_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_le⟩))
      Set.right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg_1.trans hg_2) hg_3
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_1 hg_2] at hsplit
  have hzero1 : ∫ u in (x - 1 / 2)..(x - δ / 2), g u = 0 := by
    rw [intervalIntegral.integral_of_le ha_le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hnot : u ∉ S := by
      simp only [S, Set.mem_ofPred_eq, not_lt]
      have habs : |u - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [distToInt_eq_abs_of_abs_le_half habs, abs_of_nonpos (by linarith [hu.2])]
      linarith [hu.2]
    simp [g, hnot]
  have hzero3 : ∫ u in (x + δ / 2)..(x + 1 / 2), g u = 0 := by
    rw [intervalIntegral.integral_of_le hb_le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hnot : u ∉ S := by
      simp only [S, Set.mem_ofPred_eq, not_lt]
      have habs : |u - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [distToInt_eq_abs_of_abs_le_half habs, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.1]
    simp [g, hnot]
  have hmid_eq : ∫ u in (x - δ / 2)..(x + δ / 2), g u = ∫ u in (x - δ / 2)..(x + δ / 2), F u := by
    rw [intervalIntegral.integral_of_le hmid_le, intervalIntegral.integral_of_le hmid_le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hin : u ∈ S := by
      simp only [S, Set.mem_ofPred_eq]
      have habs : |u - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [distToInt_eq_abs_of_abs_le_half habs, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp [g, hin]
  have hper_eq := integral_add_one_eq_of_periodic g hg_per (x - 1 / 2)
  have heq_end : (x - 1 / 2) + 1 = x + 1 / 2 := by ring
  rw [heq_end] at hper_eq
  calc
    ∫ u in (x - δ / 2)..(x + δ / 2), F u
        = ∫ u in (x - δ / 2)..(x + δ / 2), g u := hmid_eq.symm
    _ = ∫ u in (x - 1 / 2)..(x + 1 / 2), g u := by linarith
    _ = ∫ u in (0 : ℝ)..1, g u := hper_eq

private theorem sum_integral_wellSpaced_le {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) {F : ℝ → ℝ} (hF_nonneg : ∀ u, 0 ≤ F u)
    (hF_per : Function.Periodic F 1) (hF_int : IntervalIntegrable F volume 0 1) :
    ∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), F u ≤ ∫ u in (0 : ℝ)..1, F u := by
  let S : κ → Set ℝ := fun r => {u : ℝ | distToInt (u - α r) < δ / 2}
  have hcongr : ∀ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), F u =
      ∫ u in (0 : ℝ)..1, (S r).indicator F u := fun r _ =>
    integral_periodic_indicator_distToInt_lt hF_per hF_int hws.1 hws.2.1
  rw [Finset.sum_congr rfl hcongr]
  have hint_ind : ∀ r ∈ J, IntervalIntegrable ((S r).indicator F) volume 0 1 := by
    intro r _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hF_int ⊢
    have hS_meas : MeasurableSet (S r) :=
      (isOpen_Iio : IsOpen (Set.Iio (δ / 2))).measurableSet.preimage
        (continuous_distToInt_sub (α r)).measurable
    exact hF_int.indicator hS_meas
  rw [← intervalIntegral_finset_sum_local hint_ind]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_finset_sum_local hint_ind) hF_int fun u _ => ?_
  have hdisj : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ¬ (u ∈ S r ∧ u ∈ S s) := by
    intro r hr s hs hrs ⟨hur, hus⟩
    have h1 := hws.2.2 r hr s hs hrs
    have htri : distToInt (α r - α s) ≤ distToInt (u - α r) + distToInt (u - α s) := by
      have hdiff : α r - α s = (u - α s) + -(u - α r) := by ring
      rw [hdiff]
      calc
        distToInt ((u - α s) + -(u - α r))
            ≤ distToInt (u - α s) + distToInt (-(u - α r)) := distToInt_add_le _ _
        _ = distToInt (u - α r) + distToInt (u - α s) := by rw [distToInt_neg, add_comm]
    dsimp [S] at hur hus
    linarith [hur, hus]
  by_cases hmem : ∃ r ∈ J, u ∈ S r
  · obtain ⟨r₀, hr₀, hu₀⟩ := hmem
    have huniq : ∀ r ∈ J, r ≠ r₀ → u ∉ S r := fun r hr hne hur =>
      hdisj r hr r₀ hr₀ hne ⟨hur, hu₀⟩
    rw [Finset.sum_eq_single r₀]
    · simp [hu₀]
    · intro r hr hne
      simp [huniq r hr hne]
    · intro hnot
      exact absurd hr₀ hnot
  · push Not at hmem
    have hzero : ∑ r ∈ J, (S r).indicator F u = 0 :=
      Finset.sum_eq_zero fun r hr => by simp [hmem r hr]
    rw [hzero]
    exact hF_nonneg u

private theorem integral_norm_sq_trigPoly_shift (a : ℕ → ℂ) (M N : ℕ) (K : ℤ) :
    ∫ u in (0 : ℝ)..1, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (u * (n + K : ℤ))‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let S := Finset.Ioc M (M + N)
  have hnorm_sq : ∀ u : ℝ,
      ((‖∑ n ∈ S, a n * e (u * ((n + K : ℤ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u) := by
    intro u
    let w := ∑ n ∈ S, a n * e (u * ((n + K : ℤ) : ℝ))
    have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hw]
    dsimp [w]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← Complex.star_def, ← e_neg]
    have hexp : e (u * ((m + K : ℤ) : ℝ)) * e (-(u * ((n + K : ℤ) : ℝ))) =
        e (((m : ℤ) - (n : ℤ)) * u) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc
      a m * e (u * ((m + K : ℤ) : ℝ)) * (star (a n) * e (-(u * ((n + K : ℤ) : ℝ))))
          = a m * star (a n) * (e (u * ((m + K : ℤ) : ℝ)) * e (-(u * ((n + K : ℤ) : ℝ)))) := by
            ring
      _ = a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u) := by rw [hexp]
  have hint_term : ∀ m n : ℕ, IntervalIntegrable
      (fun u : ℝ => a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u)) volume 0 1 := by
    intro m n
    refine Continuous.intervalIntegrable ?_ 0 1
    unfold e
    fun_prop
  have hint_inner : ∀ m ∈ S, IntervalIntegrable
      (fun u : ℝ => ∑ n ∈ S, a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u)) volume 0 1 :=
    fun m _ => intervalIntegrable_finset_sum_local fun n _ => hint_term m n
  have hc_int : ((∫ u in (0 : ℝ)..1, ‖∑ n ∈ S, a n * e (u * ((n + K : ℤ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ S, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h1 : ∫ u in (0 : ℝ)..1, ((‖∑ n ∈ S, a n * e (u * ((n + K : ℤ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∫ u in (0 : ℝ)..1, ∑ m ∈ S, ∑ n ∈ S, a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u) :=
      intervalIntegral.integral_congr fun u _ => hnorm_sq u
    rw [h1, intervalIntegral_finset_sum_local hint_inner]
    have h2 : ∑ m ∈ S, ∫ u in (0 : ℝ)..1, ∑ n ∈ S, a m * star (a n) * e (((m : ℤ) - (n : ℤ)) * u) =
        ∑ m ∈ S, ∑ n ∈ S, a m * star (a n) * ∫ u in (0 : ℝ)..1, e (((m : ℤ) - (n : ℤ)) * u) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral_finset_sum_local (fun n _ => hint_term m n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
    rw [h2]
    have hint_mn : ∀ m n : ℕ,
        ∫ u in (0 : ℝ)..1, e ((((m : ℤ) : ℝ) - ((n : ℤ) : ℝ)) * u) = if m = n then 1 else 0 := by
      intro m n
      rw [show ((m : ℤ) : ℝ) - ((n : ℤ) : ℝ) = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        integral_e_int_mul]
      simp [sub_eq_zero]
    simp_rw [hint_mn]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, mul_one, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    · intro n _ hnm
      simp [Ne.symm hnm]
    · intro hnot
      exact absurd hm hnot
  exact Complex.ofReal_injective hc_int

private theorem integral_norm_sq_deriv_trigPoly_shift (a : ℕ → ℂ) (M N : ℕ) (K : ℤ) :
    ∫ u in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Ioc M (M + N),
          a n * (2 * Real.pi * ((n + K : ℤ) : ℝ) * Complex.I) * e (u * (n + K : ℤ))‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (M + N), (2 * Real.pi * ((n + K : ℤ) : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by
  let b : ℕ → ℂ := fun n => a n * (2 * Real.pi * ((n + K : ℤ) : ℝ) * Complex.I)
  have h := integral_norm_sq_trigPoly_shift b M N K
  rw [h]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp [b]
  rw [norm_mul]
  have hnorm' : ‖2 * (Real.pi : ℂ) * ((n + K : ℤ) : ℂ) * Complex.I‖ =
      |2 * Real.pi * ((n + K : ℤ) : ℝ)| := by
    have hrew : (2 * (Real.pi : ℂ) * ((n + K : ℤ) : ℂ) * Complex.I) =
        ((2 * Real.pi * ((n + K : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm', mul_pow, sq_abs, mul_comm]

/-- **Gallagher's Sobolev Large Sieve**:
for any finite `δ`-well-spaced family `α` mod `1` (`0 < δ ≤ 1`),
`∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤ (Real.pi * N + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem gallagher_large_sieve {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (a : ℕ → ℂ) (M N : ℕ) :
    ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      (Real.pi * (N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [trigPoly]
  let K : ℤ := -(M : ℤ) - ((N - 1) / 2 : ℕ) - 1
  let f : ℝ → ℂ := fun u => ∑ n ∈ Finset.Ioc M (M + N), a n * e (u * ((n + K : ℤ) : ℝ))
  let f' : ℝ → ℂ := fun u => ∑ n ∈ Finset.Ioc M (M + N),
    a n * (2 * Real.pi * ((n + K : ℤ) : ℝ) * Complex.I) * e (u * ((n + K : ℤ) : ℝ))
  have hf_eq_norm : ∀ u : ℝ, ‖f u‖ = ‖trigPoly a M N u‖ := by
    intro u
    have hshift : f u = e (u * (K : ℝ)) * trigPoly a M N u := by
      dsimp [f, trigPoly]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he : e (u * (K : ℝ)) * e (u * (n : ℝ)) = e (u * ((n + K : ℤ) : ℝ)) := by
        rw [← e_add]
        congr 1
        push_cast
        ring
      calc
        a n * e (u * ((n + K : ℤ) : ℝ))
            = a n * (e (u * (K : ℝ)) * e (u * (n : ℝ))) := by rw [he]
        _ = e (u * (K : ℝ)) * (a n * e (u * (n : ℝ))) := by ring
    rw [hshift, norm_mul, norm_e, one_mul]
  have hf_per : Function.Periodic f 1 := by
    intro u
    dsimp [f]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h : (u + 1) * ((n + K : ℤ) : ℝ) = u * ((n + K : ℤ) : ℝ) + (n + K : ℤ) := by
      push_cast; ring
    rw [h, e_add_int]
  have hf'_per : Function.Periodic f' 1 := by
    intro u
    dsimp [f']
    refine Finset.sum_congr rfl fun n _ => ?_
    have h : (u + 1) * ((n + K : ℤ) : ℝ) = u * ((n + K : ℤ) : ℝ) + (n + K : ℤ) := by
      push_cast; ring
    rw [h, e_add_int]
  have hf_diff : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hterm : ∀ n ∈ Finset.Ioc M (M + N),
        HasDerivAt (fun u : ℝ => a n * e (u * ((n + K : ℤ) : ℝ)))
          (a n * (2 * Real.pi * ((n + K : ℤ) : ℝ) * Complex.I) * e (t * ((n + K : ℤ) : ℝ))) t := by
      intro n _
      have he := hasDerivAt_e_mul ((n + K : ℤ) : ℝ) t
      have he' : HasDerivAt (fun u : ℝ => e (u * ((n + K : ℤ) : ℝ)))
          ((2 * Real.pi * ((n + K : ℤ) : ℝ) * Complex.I) * e (t * ((n + K : ℤ) : ℝ))) t := by
        simpa only [mul_comm _ ((n + K : ℤ) : ℝ)] using he
      exact (he'.const_mul (a n)).congr_deriv (by ring)
    simpa only [f, f'] using HasDerivAt.fun_sum hterm
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf_diff t).continuousAt
  have hf'_cont : Continuous f' := by
    dsimp [f', e]
    fun_prop
  have hsob : ∀ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      δ⁻¹ * (∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ ^ 2) +
        ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ * ‖f' u‖ := by
    intro r _
    rw [← hf_eq_norm (α r)]
    exact gallagher_sobolev_sq_midpoint hws.1 (fun t _ => hf_diff t) hf'_cont.continuousOn
  have hF1_per : Function.Periodic (fun u => ‖f u‖ ^ 2) 1 := fun u => by simp [hf_per u]
  have hF2_per : Function.Periodic (fun u => ‖f u‖ * ‖f' u‖) 1 := fun u => by
    simp [hf_per u, hf'_per u]
  have hF1_int : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume 0 1 :=
    (hf_cont.norm.pow 2).intervalIntegrable 0 1
  have hF2_int : IntervalIntegrable (fun u => ‖f u‖ * ‖f' u‖) volume 0 1 :=
    (hf_cont.norm.mul hf'_cont.norm).intervalIntegrable 0 1
  have hsum_sob : ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      δ⁻¹ * (∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ ^ 2) +
        ∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ * ‖f' u‖ := by
    calc
      ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2
          ≤ ∑ r ∈ J, (δ⁻¹ * (∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ ^ 2) +
              ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ * ‖f' u‖) := Finset.sum_le_sum hsob
      _ = δ⁻¹ * (∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ ^ 2) +
            ∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ * ‖f' u‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 := sum_integral_wellSpaced_le J α hws (fun u => sq_nonneg _) hF1_per hF1_int
  have h2 := sum_integral_wellSpaced_le J α hws (fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hF2_per hF2_int
  have hcs : ∫ u in (0 : ℝ)..1, ‖f u‖ * ‖f' u‖ ≤
      Real.sqrt (∫ u in (0 : ℝ)..1, ‖f u‖ ^ 2) * Real.sqrt (∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2) := by
    have hint_sq1 : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume 0 1 := hF1_int
    have hint_sq2 : IntervalIntegrable (fun u => ‖f' u‖ ^ 2) volume 0 1 :=
      (hf'_cont.norm.pow 2).intervalIntegrable 0 1
    let A := ∫ u in (0 : ℝ)..1, ‖f u‖ ^ 2
    let B := ∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2
    let C := ∫ u in (0 : ℝ)..1, ‖f u‖ * ‖f' u‖
    have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg _
    have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg _
    have hC : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
      intro t
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, (t * ‖f u‖ - ‖f' u‖) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg _
      have hexp : ∫ u in (0 : ℝ)..1, (t * ‖f u‖ - ‖f' u‖) ^ 2 = t ^ 2 * A - 2 * t * C + B := by
        have hid : ∀ u, (t * ‖f u‖ - ‖f' u‖) ^ 2 =
            t ^ 2 * ‖f u‖ ^ 2 - 2 * t * (‖f u‖ * ‖f' u‖) + ‖f' u‖ ^ 2 := fun u => by ring
        simp_rw [hid]
        rw [intervalIntegral.integral_add ((hint_sq1.const_mul (t ^ 2)).sub (hF2_int.const_mul (2 * t)))
          hint_sq2,
          intervalIntegral.integral_sub (hint_sq1.const_mul (t ^ 2)) (hF2_int.const_mul (2 * t)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hC_sq : C ^ 2 ≤ A * B := by
      rcases eq_or_lt_of_le hA with hA0 | hApos
      · have hC0 : C = 0 := by
          by_contra hCne
          have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCne)
          have hq' := hquad ((B + 1) / (2 * C))
          rw [← hA0, mul_zero, zero_sub] at hq'
          have hcalc : -2 * ((B + 1) / (2 * C)) * C + B = -1 := by
            field_simp [hCpos.ne']
            ring
          linarith
        rw [hC0, ← hA0]
        norm_num
      · have hq := hquad (C / A)
        have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hApos.ne']
          ring
        rw [hcalc, div_nonneg_iff] at hq
        rcases hq with ⟨h1', _⟩ | ⟨_, h2'⟩
        · linarith
        · linarith
    calc
      C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC_sq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
  have hI1 : ∫ u in (0 : ℝ)..1, ‖f u‖ ^ 2 = ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
    integral_norm_sq_trigPoly_shift a M N K
  have hI2 : ∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (M + N), (2 * Real.pi * ((n + K : ℤ) : ℝ)) ^ 2 * ‖a n‖ ^ 2 :=
    integral_norm_sq_deriv_trigPoly_shift a M N K
  have hbound_K : ∀ n ∈ Finset.Ioc M (M + N), |((n + K : ℤ) : ℝ)| ≤ (N : ℝ) / 2 := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hdiv : 2 * ((N - 1) / 2) ≤ N - 1 := Nat.mul_div_le (N - 1) 2
    have hdiv2 : N - 1 ≤ 2 * ((N - 1) / 2) + 1 := by omega
    rw [abs_le]
    constructor
    · have h1' : -(N : ℤ) ≤ 2 * ((n : ℤ) + K) := by
        dsimp [K]
        omega
      have h1R : -(N : ℝ) ≤ 2 * ((n + K : ℤ) : ℝ) := by exact_mod_cast h1'
      linarith
    · have h2' : 2 * ((n : ℤ) + K) ≤ (N : ℤ) := by
        dsimp [K]
        omega
      have h2R : 2 * ((n + K : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2'
      linarith
  have hI2_le : ∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2 ≤
      (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
    rw [hI2, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have habs : |2 * Real.pi * ((n + K : ℤ) : ℝ)| ≤ Real.pi * (N : ℝ) := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      have hnK := hbound_K n hn
      calc
        2 * Real.pi * |((n + K : ℤ) : ℝ)| ≤ 2 * Real.pi * ((N : ℝ) / 2) := by
          gcongr
        _ = Real.pi * (N : ℝ) := by ring
    calc
      (2 * Real.pi * ((n + K : ℤ) : ℝ)) ^ 2 = |2 * Real.pi * ((n + K : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.pi * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
  let S2 : ℝ := ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt_I2 : Real.sqrt (∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2) ≤ Real.pi * (N : ℝ) * Real.sqrt S2 := by
    calc
      Real.sqrt (∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2)
          ≤ Real.sqrt ((Real.pi * (N : ℝ)) ^ 2 * S2) := Real.sqrt_le_sqrt hI2_le
      _ = Real.sqrt ((Real.pi * (N : ℝ)) ^ 2) * Real.sqrt S2 := Real.sqrt_mul (sq_nonneg _) _
      _ = Real.pi * (N : ℝ) * Real.sqrt S2 := by
          rw [Real.sqrt_sq (by positivity)]
  have h2_bound : ∫ u in (0 : ℝ)..1, ‖f u‖ * ‖f' u‖ ≤ Real.pi * (N : ℝ) * S2 := by
    calc
      ∫ u in (0 : ℝ)..1, ‖f u‖ * ‖f' u‖
          ≤ Real.sqrt S2 * Real.sqrt (∫ u in (0 : ℝ)..1, ‖f' u‖ ^ 2) := by rwa [hI1] at hcs
      _ ≤ Real.sqrt S2 * (Real.pi * (N : ℝ) * Real.sqrt S2) := by
          gcongr
      _ = Real.pi * (N : ℝ) * (Real.sqrt S2 * Real.sqrt S2) := by ring
      _ = Real.pi * (N : ℝ) * S2 := by rw [Real.mul_self_sqrt hS2_nn]
  calc
    ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2
        ≤ δ⁻¹ * (∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ ^ 2) +
            ∑ r ∈ J, ∫ u in (α r - δ / 2)..(α r + δ / 2), ‖f u‖ * ‖f' u‖ := hsum_sob
    _ ≤ δ⁻¹ * (∫ u in (0 : ℝ)..1, ‖f u‖ ^ 2) + ∫ u in (0 : ℝ)..1, ‖f u‖ * ‖f' u‖ := by
        gcongr; exact (inv_pos.mpr hws.1).le
    _ ≤ δ⁻¹ * S2 + Real.pi * (N : ℝ) * S2 := by
        rw [hI1]; gcongr
    _ = (Real.pi * (N : ℝ) + δ⁻¹) * S2 := by ring

end GallagherSobolev

/-! ### Finite-Dimensional Duality Principle -/

section DualityPrinciple

/-- **Finite-dimensional duality principle** (equivalence of operator norm, bilinear form, and
adjoint operator norm bounds): for any finite index sets `I : Finset ι`, `J : Finset κ`, matrix
`c : κ → ι → ℂ`, and `0 ≤ D`, the three `L²` bounds are equivalent. -/
theorem duality_iff_bilinear_iff_dual {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (c : κ → ι → ℂ) {D : ℝ} (hD : 0 ≤ D) :
    ((∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
      (∀ (a : ι → ℂ) (b : κ → ℂ),
        ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
          D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2))) ∧
    ((∀ (a : ι → ℂ) (b : κ → ℂ),
        ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
          D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) ↔
      (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2)) := by
  have h12 :
      (∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
        (∀ (a : ι → ℂ) (b : κ → ℂ),
          ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
            D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) := by
    constructor
    · intro hI a b
      have hrewrite : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
        (fun r => ‖∑ n ∈ I, a n * c r n‖) (fun r => ‖b r‖)
      have hnorm : ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ≤
          ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ * ‖b r‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_star]
      have hsq : ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ^ 2 ≤
          (∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ * ‖b r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      calc
        ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ^ 2
            ≤ (∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := hsq.trans hcs
        _ ≤ (D * ∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := by
            gcongr
            exact hI a
    · intro hII a
      let b : κ → ℂ := fun r => ∑ n ∈ I, a n * c r n
      have hspec := hII a b
      have hrew : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : ∑ n ∈ I, a n * star (b r) * c r n = b r * star (b r) := by
          dsimp [b]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
        rw [h1, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hspec
      let S := ∑ r ∈ J, ‖b r‖ ^ 2
      change S ^ 2 ≤ D * (∑ n ∈ I, ‖a n‖ ^ 2) * S at hspec
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hSnn with hS0 | hSpos
      · change S ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2
        rw [← hS0]
        exact mul_nonneg hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · change S ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2
        nlinarith
  have h23 :
      (∀ (a : ι → ℂ) (b : κ → ℂ),
          ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
            D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) ↔
        (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2) := by
    constructor
    · intro hII b
      let a : ι → ℂ := fun n => star (∑ r ∈ J, b r * c r n)
      have hspec := hII a (fun r => star (b r))
      have ha_norm : ∑ n ∈ I, ‖a n‖ ^ 2 = ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp [a]
        simp only [Complex.norm_conj]
      have hb_norm : ∑ r ∈ J, ‖star (b r)‖ ^ 2 = ∑ r ∈ J, ‖b r‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Complex.star_def, Complex.norm_conj]
      have hrew : ∑ r ∈ J, ∑ n ∈ I, a n * star (star (b r)) * c r n =
          ((∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        push_cast
        refine Finset.sum_congr rfl fun n _ => ?_
        have h1 : ∑ r ∈ J, a n * star (star (b r)) * c r n =
            star (∑ r ∈ J, b r * c r n) * (∑ r ∈ J, b r * c r n) := by
          dsimp [a]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Complex.conj_conj]
          ring
        rw [h1, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ha_norm, hb_norm] at hspec
      let S := ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2
      change S ^ 2 ≤ D * S * ∑ r ∈ J, ‖b r‖ ^ 2 at hspec
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hSnn with hS0 | hSpos
      · change S ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2
        rw [← hS0]
        exact mul_nonneg hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · change S ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2
        nlinarith
    · intro hIII a b
      have hrewrite : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun n => ‖a n‖) (fun n => ‖∑ r ∈ J, star (b r) * c r n‖)
      have hnorm : ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ≤
          ∑ n ∈ I, ‖a n‖ * ‖∑ r ∈ J, star (b r) * c r n‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul]
      have hsq : ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ^ 2 ≤
          (∑ n ∈ I, ‖a n‖ * ‖∑ r ∈ J, star (b r) * c r n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hb_star := hIII (fun r => star (b r))
      have hb_norm : ∑ r ∈ J, ‖star (b r)‖ ^ 2 = ∑ r ∈ J, ‖b r‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => by simp only [Complex.star_def, Complex.norm_conj]
      rw [hb_norm] at hb_star
      calc
        ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ^ 2
            ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖∑ r ∈ J, star (b r) * c r n‖ ^ 2) := hsq.trans hcs
        _ ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (D * ∑ r ∈ J, ‖b r‖ ^ 2) := by
            gcongr
        _ = D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := by ring
  exact ⟨h12, h23⟩

/-- Equivalence between operator norm bound `∑_r ‖∑_n a_n c_{r,n}‖² ≤ D ∑_n ‖a_n‖²` and its dual
`∑_n ‖∑_r b_r c_{r,n}‖² ≤ D ∑_r ‖b_r‖²` for `0 ≤ D`. -/
theorem duality_iff {ι κ : Type*} (I : Finset ι) (J : Finset κ) (c : κ → ι → ℂ)
    {D : ℝ} (hD : 0 ≤ D) :
    (∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
      (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2) :=
  (duality_iff_bilinear_iff_dual I J c hD).1.trans (duality_iff_bilinear_iff_dual I J c hD).2

/-- Supremum form of the finite-dimensional duality principle:
`sup_{‖b‖ ≤ 1} ∑_n ‖∑_r b_r c_{r,n}‖² = sup_{‖a‖ ≤ 1} ∑_r ‖∑_n a_n c_{r,n}‖²`. -/
theorem duality_sSup_eq {ι κ : Type*} (I : Finset ι) (J : Finset κ) (c : κ → ι → ℂ) :
    sSup {x : ℝ | ∃ b : κ → ℂ, ∑ r ∈ J, ‖b r‖ ^ 2 ≤ 1 ∧
        x = ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2} =
      sSup {y : ℝ | ∃ a : ι → ℂ, ∑ n ∈ I, ‖a n‖ ^ 2 ≤ 1 ∧
        y = ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2} := by
  let S₁ : Set ℝ := {x : ℝ | ∃ b : κ → ℂ, ∑ r ∈ J, ‖b r‖ ^ 2 ≤ 1 ∧
    x = ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2}
  let S₂ : Set ℝ := {y : ℝ | ∃ a : ι → ℂ, ∑ n ∈ I, ‖a n‖ ^ 2 ≤ 1 ∧
    y = ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2}
  have hS₁_ne : S₁.Nonempty := ⟨0, fun _ => 0, by simp, by simp⟩
  have hS₂_ne : S₂.Nonempty := ⟨0, fun _ => 0, by simp, by simp⟩
  let M : ℝ := ∑ r ∈ J, ∑ n ∈ I, ‖c r n‖ ^ 2
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨M, ?_⟩
    rintro x ⟨b, hb, rfl⟩
    have hterm : ∀ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤
        (∑ r ∈ J, ‖b r‖ ^ 2) * (∑ r ∈ J, ‖c r n‖ ^ 2) := by
      intro n _
      have hnorm : ‖∑ r ∈ J, b r * c r n‖ ≤ ∑ r ∈ J, ‖b r‖ * ‖c r n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
      calc
        ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ (∑ r ∈ J, ‖b r‖ * ‖c r n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ r ∈ J, ‖b r‖ ^ 2) * (∑ r ∈ J, ‖c r n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq J (fun r => ‖b r‖) (fun r => ‖c r n‖)
    calc
      ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2
          ≤ ∑ n ∈ I, (∑ r ∈ J, ‖b r‖ ^ 2) * (∑ r ∈ J, ‖c r n‖ ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ I, 1 * (∑ r ∈ J, ‖c r n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = M := by
          simp only [one_mul, M]
          exact Finset.sum_comm
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨M, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    have hterm : ∀ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤
        (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖c r n‖ ^ 2) := by
      intro r _
      have hnorm : ‖∑ n ∈ I, a n * c r n‖ ≤ ∑ n ∈ I, ‖a n‖ * ‖c r n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_mul _ _).le)
      calc
        ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖c r n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖c r n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖c r n‖)
    calc
      ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2
          ≤ ∑ r ∈ J, (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖c r n‖ ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ r ∈ J, 1 * (∑ n ∈ I, ‖c r n‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = M := by simp [M]
  have hS₁_nn : 0 ≤ sSup S₁ := le_csSup hS₁_bdd ⟨fun _ => 0, by simp, by simp⟩
  have hS₂_nn : 0 ≤ sSup S₂ := le_csSup hS₂_bdd ⟨fun _ => 0, by simp, by simp⟩
  have hbound₂ : ∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ sSup S₂ * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    intro a
    let N := ∑ n ∈ I, ‖a n‖ ^ 2
    have hNnn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hNnn with hN0 | hNpos
    · have ha0 : ∀ n ∈ I, a n = 0 := by
        intro n hn
        have hle : ‖a n‖ ^ 2 ≤ N :=
          Finset.single_le_sum (fun m _ => sq_nonneg ‖a m‖) hn
        have h0 : ‖a n‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hzero : ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hs0 : ∑ n ∈ I, a n * c r n = 0 :=
            Finset.sum_eq_zero fun n hn => by simp [ha0 n hn]
          simp [hs0]
      change _ ≤ sSup S₂ * N
      rw [hzero, ← hN0, mul_zero]
    · let a' : ι → ℂ := fun n => ((1 / Real.sqrt N : ℝ) : ℂ) * a n
      have ha'_norm : ∑ n ∈ I, ‖a' n‖ ^ 2 ≤ 1 := by
        have hsum : ∑ n ∈ I, ‖a' n‖ ^ 2 = N⁻¹ * N := by
          calc
            ∑ n ∈ I, ‖a' n‖ ^ 2 = ∑ n ∈ I, (1 / Real.sqrt N) ^ 2 * ‖a n‖ ^ 2 := by
              refine Finset.sum_congr rfl fun n _ => ?_
              dsimp [a']
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
            _ = (1 / Real.sqrt N) ^ 2 * N := by rw [← Finset.mul_sum]
            _ = N⁻¹ * N := by
              rw [div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
        rw [hsum, inv_mul_cancel₀ hNpos.ne']
      have hmem : (∑ r ∈ J, ‖∑ n ∈ I, a' n * c r n‖ ^ 2) ∈ S₂ := ⟨a', ha'_norm, rfl⟩
      have hle := le_csSup hS₂_bdd hmem
      have heq : ∑ r ∈ J, ‖∑ n ∈ I, a' n * c r n‖ ^ 2 =
          N⁻¹ * ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 := by
        calc
          ∑ r ∈ J, ‖∑ n ∈ I, a' n * c r n‖ ^ 2
              = ∑ r ∈ J, (1 / Real.sqrt N) ^ 2 * ‖∑ n ∈ I, a n * c r n‖ ^ 2 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                have hfac : ∑ n ∈ I, a' n * c r n =
                    ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ n ∈ I, a n * c r n := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun n _ => by dsimp [a']; ring
                rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          _ = (1 / Real.sqrt N) ^ 2 * ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ = N⁻¹ * ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 := by
                rw [div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
      rw [heq, inv_mul_le_iff₀ hNpos, mul_comm N (sSup S₂)] at hle
      exact hle
  have hbound₁ : ∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ sSup S₁ * ∑ r ∈ J, ‖b r‖ ^ 2 := by
    intro b
    let N := ∑ r ∈ J, ‖b r‖ ^ 2
    have hNnn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hNnn with hN0 | hNpos
    · have hb0 : ∀ r ∈ J, b r = 0 := by
        intro r hr
        have hle : ‖b r‖ ^ 2 ≤ N :=
          Finset.single_le_sum (fun m _ => sq_nonneg ‖b m‖) hr
        have h0 : ‖b r‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hzero : ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun n _ => by
          have hs0 : ∑ r ∈ J, b r * c r n = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [hb0 r hr]
          simp [hs0]
      change _ ≤ sSup S₁ * N
      rw [hzero, ← hN0, mul_zero]
    · let b' : κ → ℂ := fun r => ((1 / Real.sqrt N : ℝ) : ℂ) * b r
      have hb'_norm : ∑ r ∈ J, ‖b' r‖ ^ 2 ≤ 1 := by
        have hsum : ∑ r ∈ J, ‖b' r‖ ^ 2 = N⁻¹ * N := by
          calc
            ∑ r ∈ J, ‖b' r‖ ^ 2 = ∑ r ∈ J, (1 / Real.sqrt N) ^ 2 * ‖b r‖ ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp [b']
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
            _ = (1 / Real.sqrt N) ^ 2 * N := by rw [← Finset.mul_sum]
            _ = N⁻¹ * N := by
              rw [div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
        rw [hsum, inv_mul_cancel₀ hNpos.ne']
      have hmem : (∑ n ∈ I, ‖∑ r ∈ J, b' r * c r n‖ ^ 2) ∈ S₁ := ⟨b', hb'_norm, rfl⟩
      have hle := le_csSup hS₁_bdd hmem
      have heq : ∑ n ∈ I, ‖∑ r ∈ J, b' r * c r n‖ ^ 2 =
          N⁻¹ * ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
        calc
          ∑ n ∈ I, ‖∑ r ∈ J, b' r * c r n‖ ^ 2
              = ∑ n ∈ I, (1 / Real.sqrt N) ^ 2 * ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
                refine Finset.sum_congr rfl fun n _ => ?_
                have hfac : ∑ r ∈ J, b' r * c r n =
                    ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ r ∈ J, b r * c r n := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by dsimp [b']; ring
                rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          _ = (1 / Real.sqrt N) ^ 2 * ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ = N⁻¹ * ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
                rw [div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
      rw [heq, inv_mul_le_iff₀ hNpos, mul_comm N (sSup S₁)] at hle
      exact hle
  have h1_le_2 : sSup S₁ ≤ sSup S₂ := by
    refine csSup_le hS₁_ne ?_
    rintro x ⟨b, hb, rfl⟩
    have hdual := ((duality_iff I J c hS₂_nn).mp hbound₂) b
    exact hdual.trans (mul_le_of_le_one_right hS₂_nn hb)
  have h2_le_1 : sSup S₂ ≤ sSup S₁ := by
    refine csSup_le hS₂_ne ?_
    rintro y ⟨a, ha, rfl⟩
    have hdual := ((duality_iff I J c hS₁_nn).mpr hbound₁) a
    exact hdual.trans (mul_le_of_le_one_right hS₁_nn ha)
  exact le_antisymm h1_le_2 h2_le_1

end DualityPrinciple

/-! ### Hilbert's Inequality and Sharp Analytic Large Sieve -/

section HilbertAndAnalyticLargeSieve

private theorem sum_inv_sq_spaced_le {R : ℕ} {x : Fin R → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i j : Fin R, i < j → δ ≤ x j - x i) (s : Fin R) :
    ∑ r : Fin R, (if r = s then 0 else (x r - x s)⁻¹ ^ 2) ≤ Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by
  have hgap : ∀ i j : Fin R, i ≤ j → (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * δ ≤ x j - x i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | _
    · simp
    · have hind : ∀ d : ℕ, ∀ (a b : Fin R), (b : ℕ) = (a : ℕ) + d → (d : ℝ) * δ ≤ x b - x a := by
        intro d
        induction d with
        | zero =>
          intro a b hab
          have : a = b := Fin.ext (by omega)
          subst this; simp
        | succ d ih =>
          intro a b hab
          have hm_lt : (a : ℕ) + d < R := by omega
          let m : Fin R := ⟨(a : ℕ) + d, hm_lt⟩
          have hm1 : (d : ℝ) * δ ≤ x m - x a := ih a m rfl
          have hm2 : δ ≤ x b - x m := hx m b (Fin.mk_lt_mk.mpr (by omega))
          push_cast
          linarith
      have hdiff : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by
        have : (i : ℕ) ≤ (j : ℕ) := hij
        omega
      exact hind ((j : ℕ) - (i : ℕ)) i j hdiff
  have hterm_le : ∀ r : Fin R,
      (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2) ≤
        if r = s then 0 else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
    intro r
    split_ifs with hrs
    · exact le_rfl
    · have hne : (r : ℕ) ≠ (s : ℕ) := fun h => hrs (Fin.ext h)
      have hdist : (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) * δ ≤ |x r - x s| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : r ≤ s := Fin.le_def.mpr hlt.le
          have hg := hgap r s hle
          have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (s : ℕ) - (r : ℕ) := by omega
          have hnonneg : 0 ≤ x s - x r := by
            have h0 : 0 ≤ (((s : ℕ) - (r : ℕ) : ℕ) : ℝ) * δ := by positivity
            linarith
          rw [hab, abs_sub_comm, abs_of_nonneg hnonneg]
          exact hg
        · have hle : s ≤ r := Fin.le_def.mpr hgt.le
          have hg := hgap s r hle
          have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (r : ℕ) - (s : ℕ) := by omega
          have hnonneg : 0 ≤ x r - x s := by
            have h0 : 0 ≤ (((r : ℕ) - (s : ℕ) : ℕ) : ℝ) * δ := by positivity
            linarith
          rw [hab, abs_of_nonneg hnonneg]
          exact hg
      have hnat_pos : 0 < Int.natAbs ((r : ℤ) - (s : ℤ)) := Int.natAbs_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < Int.natAbs ((r : ℤ) - (s : ℤ)) := Nat.cast_pos.mpr hnat_pos
      have hprod_pos : 0 < (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) * δ := mul_pos hk_pos hδ
      have hinv_le : |x r - x s|⁻¹ ≤ δ⁻¹ * (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ)⁻¹ := by
        rw [← mul_inv_rev]
        exact inv_anti₀ hprod_pos hdist
      calc
        (x r - x s)⁻¹ ^ 2 = |x r - x s|⁻¹ ^ 2 := by rw [← abs_inv, sq_abs]
        _ ≤ (δ⁻¹ * (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv_le 2
        _ = δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
            rw [mul_pow, inv_pow, inv_pow]
  have hsplit : ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) ≤
      2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
    have hlt_eq : ∑ r ∈ Finset.univ.filter (· < s),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 1 (s : ℕ), ((k : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun r _ => (s : ℕ) - (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        simp only [Finset.mem_Icc]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr₁ hr₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨(s : ℕ) - k, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (s : ℕ) - (r : ℕ) := by omega
        rw [hab]
    have hgt_eq : ∑ r ∈ Finset.univ.filter (s < ·),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 1 (R - 1 - (s : ℕ)), ((k : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun r _ => (r : ℕ) - (s : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        simp only [Finset.mem_Icc]
        have hrlt : (r : ℕ) < R := r.isLt
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr₁ hr₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hslt : (s : ℕ) < R := s.isLt
        refine ⟨⟨(s : ℕ) + k, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (r : ℕ) - (s : ℕ) := by omega
        rw [hab]
    have hlt : ∑ r ∈ Finset.univ.filter (· < s),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
      rw [hlt_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.le_of_lt s.isLt)) (fun _ _ _ => by positivity)
    have hgt : ∑ r ∈ Finset.univ.filter (s < ·),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
      rw [hgt_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => by positivity)
    have hpart : (Finset.univ : Finset (Fin R)) =
        insert s (Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot1 : s ∉ Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·) := by simp
    have hdisj : Disjoint (Finset.univ.filter (· < s)) (Finset.univ.filter (s < ·)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter] at hr1 hr2
      exact lt_asymm hr1.2 hr2.2
    calc
      ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹)
          = ∑ r ∈ Finset.univ.filter (· < s), δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ +
              ∑ r ∈ Finset.univ.filter (s < ·), δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
            conv_lhs => rw [hpart, Finset.sum_insert hnot1, Finset.sum_union hdisj]
            simp only [↓reduceIte, zero_add]
            congr 1
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hne : r ≠ s := (Finset.mem_filter.mp hr).2.ne
              simp [hne]
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hne : r ≠ s := (Finset.mem_filter.mp hr).2.ne'
              simp [hne]
      _ = δ⁻¹ ^ 2 * (∑ r ∈ Finset.univ.filter (· < s), ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ +
            ∑ r ∈ Finset.univ.filter (s < ·), ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ δ⁻¹ ^ 2 * (∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ + ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹) := by
            gcongr
      _ = 2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by ring
  have hzeta2 : ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
      hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 R) fun n _ => by positivity
    rw [hasSum_zeta_two.tsum_eq] at hsum_le
    simpa [one_div] using hsum_le
  calc
    ∑ r : Fin R, (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2)
        ≤ ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun r _ => hterm_le r
    _ ≤ 2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := hsplit
    _ ≤ 2 * δ⁻¹ ^ 2 * (Real.pi ^ 2 / 6) := by gcongr
    _ = Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by ring

/-- **Montgomery–Vaughan / Hilbert's inequality on `ℝ`**:
if `x : Fin R → ℝ` satisfies `x j - x i ≥ δ > 0` for all `i < j`, then for any `u : Fin R → ℂ`,
`‖∑ r, ∑ s, (if r = s then 0 else u r * star (u s) / (x r - x s))‖ ≤ π * δ⁻¹ * ∑ r, ‖u r‖ ^ 2`. -/
theorem hilbert_inequality_real {R : ℕ} {x : Fin R → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i j : Fin R, i < j → δ ≤ x j - x i) (u : Fin R → ℂ) :
    ‖∑ r : Fin R, ∑ s : Fin R,
        (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ))‖ ≤
      Real.pi * δ⁻¹ * ∑ r : Fin R, ‖u r‖ ^ 2 := by
  let A : Matrix (Fin R) (Fin R) ℂ := fun r s =>
    if r = s then 0 else -Complex.I / ((x r - x s : ℝ) : ℂ)
  have hA : A.IsHermitian := by
    ext r s
    rw [Matrix.conjTranspose_apply]
    dsimp [A]
    by_cases hrs : r = s
    · subst hrs
      simp
    · simp only [hrs, Ne.symm hrs, ↓reduceIte, map_div₀, map_neg,
        Complex.conj_I, neg_neg, Complex.conj_ofReal]
      have hne : ((x r : ℂ) - (x s : ℂ)) ≠ 0 := by
        have hneR : x r ≠ x s := by
          rcases lt_or_gt_of_ne hrs with h | h
          · linarith [hx r s h]
          · linarith [hx s r h]
        exact_mod_cast sub_ne_zero.mpr hneR
      have hne' : ((x s : ℂ) - (x r : ℂ)) ≠ 0 := by
        have : ((x s : ℂ) - (x r : ℂ)) = -((x r : ℂ) - (x s : ℂ)) := by ring
        rw [this]
        exact neg_ne_zero.mpr hne
      push_cast
      field_simp [hne, hne']
      ring
  have heig_bd : ∀ j : Fin R, |hA.eigenvalues j| ≤ Real.pi * δ⁻¹ := by
    intro j
    let lam : ℝ := hA.eigenvalues j
    let v : Fin R → ℂ := ⇑(hA.eigenvectorBasis j)
    have hv_norm : ∑ r : Fin R, ‖v r‖ ^ 2 = 1 := by
      have h1 : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow]
      have h2 := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis j)
      rw [h1] at h2
      exact h2.symm
    have hv_eig : A *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
    have hv_coord : ∀ r : Fin R,
        ∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ)) =
          Complex.I * (lam : ℂ) * v r := by
      intro r
      have hrow := congrFun hv_eig r
      simp only [Matrix.mulVec, dotProduct, A, Pi.smul_apply, smul_eq_mul] at hrow
      have hmul := congrArg (Complex.I * ·) hrow
      rw [Finset.mul_sum] at hmul
      calc
        ∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))
            = ∑ s : Fin R, Complex.I * ((if r = s then (0 : ℂ) else -Complex.I / ((x r - x s : ℝ) : ℂ)) * v s) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hsr : s = r
              · simp [hsr]
              · simp only [hsr, Ne.symm hsr, ↓reduceIte]
                ring_nf
                rw [Complex.I_sq]
                ring
        _ = Complex.I * ((lam : ℂ) * v r) := hmul
        _ = Complex.I * (lam : ℂ) * v r := by ring
    have hlam_sq : ((lam ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) := by
      have h1 : ((lam ^ 2 : ℝ) : ℂ) =
          ∑ r : Fin R, ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) := by
        have hr : ∑ r : Fin R, ‖(lam : ℂ) * v r‖ ^ 2 = lam ^ 2 * ∑ r : Fin R, ‖v r‖ ^ 2 := by
          simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
        rw [hv_norm, mul_one] at hr
        have hsumC : ((∑ r : Fin R, ‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) =
            ∑ r : Fin R, ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) := Complex.ofReal_sum _ _
        rw [← hsumC, hr]
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2 : ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) =
          (Complex.I * (lam : ℂ) * v r) * star (Complex.I * (lam : ℂ) * v r) := by
        have hn : ‖Complex.I * (lam : ℂ) * v r‖ = ‖(lam : ℂ) * v r‖ := by
          rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
        rw [← hn, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h2, ← hv_coord r, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    have hsum_expand :
        ∑ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) =
        ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
            ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
          ∑ s : Fin R, ∑ t : Fin R,
            if s = t then 0 else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                  ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
      have hexp1 : ∀ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) =
          ∑ s : Fin R, ∑ t : Fin R,
            if r = s ∨ r = t then 0 else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) := by
        intro r
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hsr : s = r <;> by_cases htr : t = r
        · simp [hsr, htr]
        · simp [hsr, htr]
        · simp [hsr, htr]
        · simp only [hsr, htr, Ne.symm hsr, Ne.symm htr, or_self, ↓reduceIte]
          ring
      simp_rw [hexp1]
      rw [Finset.sum_comm]
      have hswap2 : (∑ s : Fin R, ∑ r : Fin R, ∑ t : Fin R,
          if r = s ∨ r = t then (0 : ℂ) else
            v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
          ∑ s : Fin R, ∑ t : Fin R, ∑ r : Fin R,
            if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
      rw [hswap2]
      -- Split s = t and s ≠ t
      have hsplit_st : ∀ s : Fin R,
          (∑ t : Fin R, ∑ r : Fin R,
            if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
          ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
            ∑ t : Fin R, if s = t then 0 else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                  ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
        intro s
        have hdiag_t :
            (∑ r : Fin R, if r = s ∨ r = s then (0 : ℂ) else
              v s * star (v s) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x s : ℝ) : ℂ)⁻¹)) =
            ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hrs : r = s
          · simp [hrs]
          · simp only [hrs, or_self, ↓reduceIte, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.ofReal_inv]
            ring
        have hoff_t : ∀ t : Fin R, s ≠ t →
            (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
          intro t hst
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hcond : r = s ∨ r = t
          · simp [hcond]
          · simp only [hcond, ↓reduceIte]
            rw [not_or] at hcond
            have h1 : ((x r - x s : ℝ) : ℂ) ≠ 0 := by
              have hne : x r ≠ x s := by
                rcases lt_or_gt_of_ne hcond.1 with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            have h2 : ((x r - x t : ℝ) : ℂ) ≠ 0 := by
              have hne : x r ≠ x t := by
                rcases lt_or_gt_of_ne hcond.2 with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            have h3 : ((x s - x t : ℝ) : ℂ) ≠ 0 := by
              have hne : x s ≠ x t := by
                rcases lt_or_gt_of_ne hst with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            push_cast at h1 h2 h3 ⊢
            field_simp [h1, h2, h3]
            ring
        calc
          (∑ t : Fin R, ∑ r : Fin R,
              if r = s ∨ r = t then (0 : ℂ) else
                v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹))
              = (∑ r : Fin R, if r = s ∨ r = s then (0 : ℂ) else
                  v s * star (v s) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x s : ℝ) : ℂ)⁻¹)) +
                ∑ t ∈ Finset.univ.erase s, ∑ r : Fin R,
                  if r = s ∨ r = t then (0 : ℂ) else
                    v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
          _ = ((‖v s‖ ^ 2 : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
              ∑ t : Fin R, if s = t then 0 else
                v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                  ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                    ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [hdiag_t]
                congr 1
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
                simp only [ite_true, zero_add]
                refine Finset.sum_congr rfl fun t ht => ?_
                have hst : s ≠ t := (Finset.mem_erase.mp ht).1.symm
                simp only [hst, ↓reduceIte]
                exact hoff_t t hst
      simp_rw [hsplit_st, Finset.sum_add_distrib]
    have hinner_split : ∀ s t : Fin R, s ≠ t →
        ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
            ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
            (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) +
            2 * ((x s - x t : ℝ) : ℂ)⁻¹ := by
      intro s t hst
      have hs_val : (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
            ((x t - x s : ℝ) : ℂ)⁻¹ := by
        have h1 : ∀ r : Fin R,
            (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) =
              (if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
                (if r = t then ((x t - x s : ℝ) : ℂ)⁻¹ else 0) := by
          intro r
          by_cases hrs : r = s <;> by_cases hrt : r = t
          · exact absurd (hrs.symm.trans hrt) hst
          · simp [hrs, hst]
          · simp [hrt, hst.symm]
          · simp [hrs, hrt]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      have ht_val : (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) -
            ((x s - x t : ℝ) : ℂ)⁻¹ := by
        have h1 : ∀ r : Fin R,
            (if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) =
              (if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) -
                (if r = s then ((x s - x t : ℝ) : ℂ)⁻¹ else 0) := by
          intro r
          by_cases hrs : r = s <;> by_cases hrt : r = t
          · exact absurd (hrs.symm.trans hrt) hst
          · simp [hrs, hst]
          · simp [hrt, hst.symm]
          · simp [hrs, hrt]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      have hterm_sub : ∀ r : Fin R,
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) =
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := fun r => by
        split_ifs <;> simp
      simp_rw [hterm_sub, Finset.sum_sub_distrib, hs_val, ht_val]
      have hneg_inv : ((x t - x s : ℝ) : ℂ)⁻¹ = -((x s - x t : ℝ) : ℂ)⁻¹ := by
        rw [show (x t - x s : ℝ) = -(x s - x t) by ring, Complex.ofReal_neg, inv_neg]
      rw [hneg_inv]
      ring
    have hoff_cancel :
        (∑ s : Fin R, ∑ t : Fin R,
          if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹)) =
        2 * ∑ s : Fin R, ∑ t : Fin R,
          if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ) := by
      have hrew : ∀ s t : Fin R,
          (if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹)) =
          (if s = t then 0 else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) -
          (if s = t then 0 else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) +
          (if s = t then 0 else
            2 * (v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ))) := by
        intro s t
        by_cases hst : s = t
        · simp [hst]
        · simp only [hst, ↓reduceIte, hinner_split s t hst, Complex.ofReal_pow, Complex.ofReal_inv]
          ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h34 :
          (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) =
          (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) := by
        have hS3 :
            (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) =
            -Complex.I * (lam : ℂ) * ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) := by
          calc
            _ = ∑ s : Fin R, v s * (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) *
                  (∑ t : Fin R, if t = s then (0 : ℂ) else star (v t) / ((x s - x t : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                by_cases hst : s = t
                · simp [hst]
                · simp only [hst, Ne.symm hst, ↓reduceIte]; ring
            _ = ∑ s : Fin R, v s * (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) *
                  (-Complex.I * (lam : ℂ) * star (v s)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have hstar := congrArg star (hv_coord s)
                rw [star_sum] at hstar
                have hstar_eq : (∑ t : Fin R, if t = s then (0 : ℂ) else star (v t) / ((x s - x t : ℝ) : ℂ)) =
                    ∑ t : Fin R, star (if t = s then (0 : ℂ) else v t / ((x s - x t : ℝ) : ℂ)) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  split_ifs <;> simp
                rw [hstar_eq, hstar]
                simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
            _ = -Complex.I * (lam : ℂ) * ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
                  (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hvsq : v s * star (v s) = ((‖v s‖ ^ 2 : ℝ) : ℂ) := by
                  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
                rw [← hvsq]
                ring
        have hS4 :
            (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) =
            -Complex.I * (lam : ℂ) * ∑ t : Fin R, ((‖v t‖ ^ 2 : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := by
          rw [Finset.sum_comm]
          calc
            _ = ∑ t : Fin R, star (v t) * (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) *
                  (∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x s - x t : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                by_cases hst : s = t
                · simp [hst]
                · simp only [hst, ↓reduceIte]; ring
            _ = ∑ t : Fin R, star (v t) * (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) *
                  (-Complex.I * (lam : ℂ) * v t) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                have hneg : (∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x s - x t : ℝ) : ℂ)) =
                    -(∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x t - x s : ℝ) : ℂ)) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  split_ifs with hst
                  · simp
                  · rw [show (x s - x t : ℝ) = -(x t - x s) by ring, Complex.ofReal_neg, div_neg]
                rw [hneg, hv_coord t]
                ring
            _ = -Complex.I * (lam : ℂ) * ∑ t : Fin R, ((‖v t‖ ^ 2 : ℝ) : ℂ) *
                  (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hvsq : v t * star (v t) = ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
                  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
                rw [← hvsq]
                ring
        rw [hS3, hS4]
      rw [h34, sub_self, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hlam_eq := hlam_sq.trans hsum_expand
    rw [hoff_cancel] at hlam_eq
    let S1 : ℝ := ∑ s : Fin R, ‖v s‖ ^ 2 *
      ∑ r : Fin R, (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2)
    have hS1_eq : ((S1 : ℝ) : ℂ) =
        ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
          ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) := by
      dsimp [S1]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    have hS5_norm : ‖∑ s : Fin R, ∑ t : Fin R,
        if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ S1 := by
      calc
        ‖∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖
            ≤ ∑ s : Fin R, ∑ t : Fin R,
                ‖if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => norm_sum_le _ _)
        _ ≤ ∑ s : Fin R, ∑ t : Fin R,
              (if s = t then (0 : ℝ) else ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) * (x s - x t)⁻¹ ^ 2) := by
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
            by_cases hst : s = t
            · simp [hst]
            · simp only [hst, ↓reduceIte, norm_mul, norm_star, Complex.norm_real,
                Real.norm_of_nonneg (sq_nonneg _)]
              have ham : ‖v s‖ * ‖v t‖ ≤ (‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2 := by
                nlinarith [sq_nonneg (‖v s‖ - ‖v t‖)]
              exact mul_le_mul_of_nonneg_right ham (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (∑ s : Fin R, ‖v s‖ ^ 2 *
                ∑ t : Fin R, (if t = s then (0 : ℝ) else (x t - x s)⁻¹ ^ 2)) +
              (1 / 2 : ℝ) * (∑ t : Fin R, ‖v t‖ ^ 2 *
                ∑ s : Fin R, (if s = t then (0 : ℝ) else (x s - x t)⁻¹ ^ 2)) := by
            have hhalf : ∀ s t : Fin R,
                (if s = t then (0 : ℝ) else ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) * (x s - x t)⁻¹ ^ 2) =
                (1 / 2 : ℝ) * (‖v s‖ ^ 2 * (if t = s then (0 : ℝ) else (x t - x s)⁻¹ ^ 2)) +
                (1 / 2 : ℝ) * (‖v t‖ ^ 2 * (if s = t then (0 : ℝ) else (x s - x t)⁻¹ ^ 2)) := by
              intro s t
              by_cases hst : s = t
              · simp [hst]
              · simp only [hst, Ne.symm hst, ↓reduceIte]
                have hsq : (x t - x s)⁻¹ ^ 2 = (x s - x t)⁻¹ ^ 2 := by
                  rw [show x t - x s = -(x s - x t) by ring, inv_neg, neg_sq]
                rw [hsq]
                ring
            simp_rw [hhalf, Finset.sum_add_distrib]
            congr 1
            · simp_rw [← Finset.mul_sum]
            · rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
        _ = S1 := by dsimp [S1]; ring
    have hS1_le : S1 ≤ Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by
      calc
        S1 ≤ ∑ s : Fin R, ‖v s‖ ^ 2 * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_spaced_le hδ hx s) (sq_nonneg _)
        _ = (∑ s : Fin R, ‖v s‖ ^ 2) * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by rw [← Finset.sum_mul]
        _ = Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by rw [hv_norm, one_mul]
    have hlam_norm : lam ^ 2 ≤ 3 * S1 := by
      have hnorm_eq := congrArg norm hlam_eq
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg lam), ← hS1_eq] at hnorm_eq
      calc
        lam ^ 2 ≤ ‖((S1 : ℝ) : ℂ)‖ + ‖2 * ∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ :=
          hnorm_eq.le.trans (norm_add_le _ _)
        _ = S1 + 2 * ‖∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun s _ =>
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ => by split_ifs <;> positivity)),
            norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ S1 + 2 * S1 := by gcongr
        _ = 3 * S1 := by ring
    have hlam_sq_le : lam ^ 2 ≤ (Real.pi * δ⁻¹) ^ 2 := by
      calc
        lam ^ 2 ≤ 3 * S1 := hlam_norm
        _ ≤ 3 * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by gcongr
        _ = (Real.pi * δ⁻¹) ^ 2 := by ring
    have hpi_nn : 0 ≤ Real.pi * δ⁻¹ := mul_nonneg Real.pi_pos.le (inv_pos.mpr hδ).le
    rw [← abs_of_nonneg hpi_nn]
    exact sq_le_sq.mp (by simpa [sq_abs] using hlam_sq_le)
  -- Express bilinear form in the orthonormal eigenvector basis
  let b := hA.eigenvectorBasis
  let uVec : EuclideanSpace ℂ (Fin R) := WithLp.toLp 2 u
  have hinner_eq :
      ⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ =
        -Complex.I * ∑ r : Fin R, ∑ s : Fin R,
          (if r = s then (0 : ℂ) else star (u r) * u s / ((x r - x s : ℝ) : ℂ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, uVec, WithLp.ofLp_toLp, dotProduct, Matrix.mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [A]
    split_ifs <;> ring
  have hspec_sum :
      ⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ =
        ∑ j : Fin R, ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hu_exp : uVec = ∑ j : Fin R, ⟪b j, uVec⟫_ℂ • b j := (b.sum_repr' uVec).symm
    have hAu : Matrix.toEuclideanLin A uVec =
        ∑ j : Fin R, (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) • b j := by
      calc
        Matrix.toEuclideanLin A uVec
            = Matrix.toEuclideanLin A (∑ j : Fin R, ⟪b j, uVec⟫_ℂ • b j) := by rw [← hu_exp]
        _ = ∑ j : Fin R, ⟪b j, uVec⟫_ℂ • Matrix.toEuclideanLin A (b j) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
        _ = ∑ j : Fin R, (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) • b j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have heig : Matrix.toEuclideanLin A (b j) = (hA.eigenvalues j : ℂ) • b j := by
              ext k
              have hmv := congrFun (hA.mulVec_eigenvectorBasis j) k
              simpa [Matrix.toLpLin_apply, b, RCLike.real_smul_eq_coe_smul] using hmv
            rw [heig, smul_smul]
    rw [hAu, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]
    have h1 : ⟪uVec, b j⟫_ℂ = star ⟪b j, uVec⟫_ℂ := by
      simp
    have h2 : star ⟪b j, uVec⟫_ℂ * ⟪b j, uVec⟫_ℂ = ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc
      (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) * ⟪uVec, b j⟫_ℂ
          = (hA.eigenvalues j : ℂ) * (star ⟪b j, uVec⟫_ℂ * ⟪b j, uVec⟫_ℂ) := by
            rw [h1]; ring
      _ = ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [h2]
  have hnorm_parseval : ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 = ∑ r : Fin R, ‖u r‖ ^ 2 := by
    have h1 : ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 = ‖uVec‖ ^ 2 :=
      b.sum_sq_norm_inner_right uVec
    have h2 : ‖uVec‖ ^ 2 = ∑ r : Fin R, ‖u r‖ ^ 2 := by
      simpa [uVec] using EuclideanSpace.norm_sq_eq uVec
    exact h1.trans h2
  have hstar_sum :
      ‖∑ r : Fin R, ∑ s : Fin R,
          (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ))‖ =
        ‖⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ‖ := by
    rw [hinner_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [← norm_star]
    congr 1
    rw [star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hstar_sum, hspec_sum]
  calc
    ‖∑ j : Fin R, ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ∑ j : Fin R, ‖((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin R, |hA.eigenvalues j| * ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ j : Fin R, (Real.pi * δ⁻¹) * ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (heig_bd j) (sq_nonneg _)
    _ = Real.pi * δ⁻¹ * ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = Real.pi * δ⁻¹ * ∑ r : Fin R, ‖u r‖ ^ 2 := by rw [hnorm_parseval]

/-! ### Cesàro Limit, Hilbert's Inequality on ℝ / ℤ, and the Sharp Analytic Large Sieve -/

private theorem cesaro_tendsto_complex {s : ℕ → ℂ} {L : ℂ}
    (hs : Filter.Tendsto s Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun K : ℕ => (((2 * K + 1 : ℕ) : ℂ))⁻¹ * ∑ M ∈ Finset.range (2 * K + 1), s M)
      Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hs (ε / 2) (by positivity)
  let B : ℝ := ∑ M ∈ Finset.range N0, ‖s M - L‖
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨K0, hK0⟩ := exists_nat_gt (B / ε)
  refine ⟨max N0 K0, fun K hK => ?_⟩
  have hK_K0 : K0 ≤ K := (le_max_right N0 K0).trans hK
  have hK_N0 : N0 ≤ 2 * K + 1 := by omega
  let D : ℝ := (2 * K + 1 : ℕ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdiff : (((2 * K + 1 : ℕ) : ℂ))⁻¹ * ∑ M ∈ Finset.range (2 * K + 1), s M - L =
      ((D : ℂ)⁻¹) * ∑ M ∈ Finset.range (2 * K + 1), (s M - L) := by
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hDE : ((2 * K + 1 : ℕ) : ℂ) = (D : ℂ) := by simp [D]
    have hcard : ((Finset.range (2 * K + 1)).card : ℂ) = (D : ℂ) := by
      simp [D]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hDE]
    field_simp [hDc]
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  have hsplit : ∑ M ∈ Finset.range (2 * K + 1), ‖s M - L‖ =
      B + ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖ := by
    rw [← Finset.sum_range_add_sum_Ico (fun M => ‖s M - L‖) hK_N0]
  have hnorm_sum : ‖∑ M ∈ Finset.range (2 * K + 1), (s M - L)‖ ≤
      ∑ M ∈ Finset.range (2 * K + 1), ‖s M - L‖ := norm_sum_le _ _
  have htail : ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖ ≤ D * (ε / 2) := by
    calc
      ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖
          ≤ ∑ _M ∈ Finset.Ico N0 (2 * K + 1), (ε / 2) := by
            refine Finset.sum_le_sum fun M hM => ?_
            have hMge : N0 ≤ M := (Finset.mem_Ico.mp hM).1
            exact le_of_lt (by simpa [dist_eq_norm] using hN0 M hMge)
      _ = (((2 * K + 1 - N0 : ℕ) : ℝ)) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ D * (ε / 2) := by
            have hle : ((2 * K + 1 - N0 : ℕ) : ℝ) ≤ D := by
              dsimp [D]; exact_mod_cast Nat.sub_le (2 * K + 1) N0
            exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hB_lt : B < D * (ε / 2) := by
    have hK0_lt : B / ε < K0 := hK0
    have hK_lt : B / ε < (K : ℝ) := hK0_lt.trans_le (by exact_mod_cast hK_K0)
    have hB_lt' : B < K * ε := (div_lt_iff₀ hε).mp hK_lt
    have hKD : K * ε ≤ D * (ε / 2) := by
      dsimp [D]
      push_cast
      nlinarith
    exact hB_lt'.trans_le hKD
  calc
    (D⁻¹) * ‖∑ M ∈ Finset.range (2 * K + 1), (s M - L)‖
        ≤ D⁻¹ * (B + D * (ε / 2)) := by
          gcongr
          exact hnorm_sum.trans (hsplit.symm ▸ add_le_add (le_refl B) htail)
    _ < D⁻¹ * (D * (ε / 2) + D * (ε / 2)) := by gcongr
    _ = ε := by field_simp [hD_pos.ne']; ring

private theorem zpow_neg_one_pow_neg (m : ℤ) : ((-1 : ℂ) ^ (-m)) = (-1 : ℂ) ^ m := by
  rw [zpow_neg]
  have h : (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      norm_num
    · right
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]
      norm_num
  rcases h with h1 | h2
  · rw [h1, inv_one]
  · rw [h2]; norm_num

private theorem sum_Icc_sub_eq_cesaro (f : ℤ → ℂ) (K : ℕ) :
    ∑ k1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k1 - k2) =
      ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m := by
  have h1 :
      ∑ k1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k1 - k2) =
        ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
    let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hcard : ∀ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
        (S.filter fun k1 => k1 - m ∈ S).card = 2 * K + 1 - m.natAbs := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hmabs : m.natAbs ≤ 2 * K := by omega
      have heq : S.filter (fun k1 => k1 - m ∈ S) =
          Finset.Icc (max (-(K : ℤ)) (m - (K : ℤ))) (min (K : ℤ) ((K : ℤ) + m)) := by
        ext x
        simp only [Finset.mem_filter, S, Finset.mem_Icc, le_min_iff, max_le_iff]
        omega
      rw [heq, Int.card_Icc]
      omega
    have hrhs_expand :
        ∑ k1 ∈ S, ∑ k2 ∈ S, f (k1 - k2) =
          ∑ k1 ∈ S, ∑ k2 ∈ S,
            ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              (if k1 - k2 = m then f m else 0) := by
      refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      rw [Finset.sum_eq_single (k1 - k2)]
      · simp
      · intro m _ hm
        simp [hm.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_Icc] at hk1 hk2 ⊢
        omega
    rw [hrhs_expand]
    calc
      ∑ k1 ∈ S, ∑ k2 ∈ S, ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (if k1 - k2 = m then f m else 0)
          = ∑ k1 ∈ S, ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) := by
            refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
            ∑ k1 ∈ S, ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
            (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hinner : ∑ k1 ∈ S, ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) =
                ∑ k1 ∈ S, (if k1 - m ∈ S then f m else 0) := by
              refine Finset.sum_congr rfl fun k1 _ => ?_
              by_cases hmem : k1 - m ∈ S
              · simp only [hmem, ↓reduceIte]
                rw [Finset.sum_eq_single (k1 - m)]
                · simp
                · intro k2 _ hk2
                  simp [show k1 - k2 ≠ m by omega]
                · intro hnot
                  exact absurd hmem hnot
              · simp only [hmem, ↓reduceIte]
                refine Finset.sum_eq_zero fun k2 hk2 => ?_
                have hne : k1 - k2 ≠ m := by
                  intro heq
                  apply hmem
                  have : k1 - m = k2 := by omega
                  rwa [this]
                simp [hne]
            rw [hinner, ← Finset.sum_filter, Finset.sum_const, hcard m hm, nsmul_eq_mul]
  have h2 :
      ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
        ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
    have hsplit :
        ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
          ∑ M ∈ Finset.range (2 * K + 1),
            ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              (if m.natAbs ≤ M then f m else 0) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMle : M ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆
          Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ) := by
        intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hmabs : m.natAbs ≤ 2 * K := by omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfc : ((Finset.range (2 * K + 1)).filter fun M => m.natAbs ≤ M) =
        Finset.Ico m.natAbs (2 * K + 1) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfc, Nat.card_Ico, nsmul_eq_mul]
  exact h1.trans h2.symm

private theorem tendsto_sum_neg_one_pow_div {t : ℝ} (ht : ∀ k : ℤ, t ≠ (k : ℝ)) :
    Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (-1 : ℂ) ^ m / ((t : ℂ) + (m : ℂ)))
      Filter.atTop (𝓝 ((Real.pi / Real.sin (Real.pi * t) : ℝ) : ℂ)) := by
  have ht2_mem : ((t / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re, Complex.ofReal_re] at hre
    exact ht (2 * n) (by push_cast; linarith)
  have ht12_mem : (((t + 1) / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re, Complex.ofReal_re] at hre
    exact ht (2 * n - 1) (by push_cast; linarith)
  have hcot_even := (summable_cotTerm ht2_mem).hasSum.tendsto_sum_nat
  have hcot_odd := (summable_cotTerm ht12_mem).hasSum.tendsto_sum_nat
  rw [← cot_series_rep' ht2_mem] at hcot_even
  rw [← cot_series_rep' ht12_mem] at hcot_odd
  have ht_ne : ∀ k : ℤ, (t : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.zero_re] at hre
    exact ht (-k) (by push_cast; linarith)
  have hsum_even : ∀ N : ℕ,
      (1 / 2 : ℂ) * (1 / ((t / 2 : ℝ) : ℂ) + ∑ j ∈ Finset.range N, cotTerm ((t / 2 : ℝ) : ℂ) j) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, neg_zero,
        Finset.Icc_self, Finset.sum_singleton, mul_zero, Int.cast_zero]
      have h0 : (t : ℂ) ≠ 0 := by simpa using ht_ne 0
      push_cast; field_simp [h0]
    | succ N ih =>
      have hterm_e : (1 / 2 : ℂ) * cotTerm ((t / 2 : ℝ) : ℂ) N =
          (1 : ℂ) / ((t : ℂ) + ((2 * (-((N + 1 : ℕ) : ℤ)) : ℤ) : ℂ)) +
            (1 : ℂ) / ((t : ℂ) + ((2 * ((N + 1 : ℕ) : ℤ) : ℤ) : ℂ)) := by
        dsimp [cotTerm]
        simp only [one_div, mul_add]
        rw [← mul_inv, ← mul_inv]
        congr 1 <;> congr 1 <;> [push_cast; push_cast] <;> ring
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih, hterm_e, hIcc, Finset.sum_insert,
        Finset.sum_insert]
      · push_cast; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_odd : ∀ N : ℕ,
      (1 / 2 : ℂ) * (1 / (((t + 1) / 2 : ℝ) : ℂ) +
          ∑ j ∈ Finset.range N, cotTerm (((t + 1) / 2 : ℝ) : ℂ) j) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, neg_zero,
        Finset.Icc_self, Finset.sum_singleton, mul_zero, zero_add, Int.cast_one]
      have h1 : (t : ℂ) + 1 ≠ 0 := by simpa using ht_ne 1
      have h1' : (((t + 1) / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; apply h1; push_cast at h0; linear_combination 2 * h0
      push_cast; field_simp [h1, h1']
    | succ N ih =>
      have hterm_o : (1 / 2 : ℂ) * cotTerm (((t + 1) / 2 : ℝ) : ℂ) N =
          (1 : ℂ) / ((t : ℂ) + ((2 * (-((N + 1 : ℕ) : ℤ)) + 1 : ℤ) : ℂ)) +
            (1 : ℂ) / ((t : ℂ) + ((2 * ((N + 1 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) := by
        dsimp [cotTerm]
        simp only [one_div, mul_add]
        rw [← mul_inv, ← mul_inv]
        congr 1 <;> congr 1 <;> [push_cast; push_cast] <;> ring
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih, hterm_o, hIcc, Finset.sum_insert,
        Finset.sum_insert]
      · push_cast; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  let L : ℂ := ((Real.pi / Real.sin (Real.pi * t) : ℝ) : ℂ)
  have hlim_eq :
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) = L := by
    have hsin_nz : Real.sin (Real.pi * t) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hk' : k * Real.pi = Real.pi * (k : ℝ) := mul_comm _ _
      exact ht k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
    have hth : (Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ) + (Real.pi : ℂ) / 2 := by
      push_cast; ring
    have hsin2 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) =
        2 * Complex.sin ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) *
          Complex.cos ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) := by
      have := Complex.sin_two_mul ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))
      convert this using 2
      push_cast; ring
    have hsin_th : Complex.sin ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      apply hsin_nz
      have hc0 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) = 0 := by rw [hsin2, h0, mul_zero, zero_mul]
      have hre := congrArg Complex.re hc0
      rw [← Complex.ofReal_mul, Complex.sin_ofReal_re] at hre
      exact hre
    have hcos_th : Complex.cos ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      apply hsin_nz
      have hc0 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) = 0 := by rw [hsin2, h0, mul_zero]
      have hre := congrArg Complex.re hc0
      rw [← Complex.ofReal_mul, Complex.sin_ofReal_re] at hre
      exact hre
    have htrig : Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) -
        Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)) =
        2 / Complex.sin ((Real.pi : ℂ) * (t : ℂ)) := by
      rw [hth, Complex.cot, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two, hsin2]
      have hid := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))
      field_simp [hsin_th, hcos_th]
      linear_combination hid
    calc
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)))
          = (1 / 2 : ℂ) * (Real.pi : ℂ) *
              (Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) -
                Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * (Real.pi : ℂ) * (2 / Complex.sin ((Real.pi : ℂ) * (t : ℂ))) := by rw [htrig]
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (t : ℂ)) := by ring
      _ = L := by dsimp [L]; rw [Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_sin]
  let T : ℕ → ℂ := fun N =>
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) -
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)))
  have hT_tendsto : Filter.Tendsto T Filter.atTop (𝓝 L) := by
    have hev0 := (hcot_even.const_add (1 / ((t / 2 : ℝ) : ℂ))).const_mul (1 / 2 : ℂ)
    have hodd0 := (hcot_odd.const_add (1 / (((t + 1) / 2 : ℝ) : ℂ))).const_mul (1 / 2 : ℂ)
    have hlim_hev : (1 / 2 : ℂ) * (1 / ((t / 2 : ℝ) : ℂ) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) - 1 / ((t / 2 : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) := by ring
    have hlim_hodd : (1 / 2 : ℂ) * (1 / (((t + 1) / 2 : ℝ) : ℂ) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)) -
          1 / (((t + 1) / 2 : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) := by ring
    rw [hlim_hev] at hev0
    rw [hlim_hodd] at hodd0
    have hev : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ)))
        Filter.atTop (𝓝 ((1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))))) :=
      hev0.congr (fun (N : ℕ) => hsum_even N)
    have hodd : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)))
        Filter.atTop (𝓝 ((1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))))) :=
      hodd0.congr (fun (N : ℕ) => hsum_odd N)
    have hdiff_t := hev.sub hodd
    rw [hlim_eq] at hdiff_t
    exact hdiff_t
  let S : ℕ → ℂ := fun M =>
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (-1 : ℂ) ^ m / ((t : ℂ) + (m : ℂ))
  have hS_even : ∀ N : ℕ, S (2 * N) = T N + (1 : ℂ) / ((t : ℂ) + ((2 * N + 1 : ℤ) : ℂ)) := by
    intro N
    dsimp [S, T]
    have hT_split :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) -
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ))) +
          (1 : ℂ) / ((t : ℂ) + ((2 * N + 1 : ℤ) : ℂ)) =
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ (2 * k) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) +
          (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), (-1 : ℂ) ^ (2 * k + 1) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ))) := by
      have hpe : ∀ k : ℤ, (-1 : ℂ) ^ (2 * k) = 1 := fun k => by
        rw [zpow_mul]; norm_num
      have hpo : ∀ k : ℤ, (-1 : ℂ) ^ (2 * k + 1) = -1 := fun k => by
        rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
      simp_rw [hpe, hpo, neg_div, Finset.sum_neg_distrib]
      have hIcc_top : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs =>
        arg 1; arg 2
        rw [hIcc_top, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      ring
    rw [hT_split]
    have hsplit_par : Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) =
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (2 * ·)) ∪
          ((Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image (fun k => 2 * k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; exact ⟨k, by omega, by ring⟩
        · right; exact ⟨k, by omega, rfl⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (2 * ·))
        ((Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image (fun k => 2 * k + 1)) := by
      rw [Finset.disjoint_left]
      rintro m hm1 hm2
      rw [Finset.mem_image] at hm1 hm2
      rcases hm1 with ⟨k1, _, rfl⟩
      rcases hm2 with ⟨k2, _, h⟩
      omega
    push_cast
    rw [hsplit_par, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => by omega),
      Finset.sum_image (fun x _ y _ h => by omega)]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one]
  have hdiff_bound : Filter.Tendsto (fun M : ℕ => S M - T (M / 2)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (|t| + 3 / ε + 4)
    refine ⟨M0, fun M hM => ?_⟩
    rw [dist_zero_right]
    have hMgt : |t| + 3 / ε + 4 < (M : ℝ) := hM0.trans_le (by exact_mod_cast hM)
    have hsub_eq : S M - T (M / 2) =
        if Even M then (1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))
        else (1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
          (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ)) +
          (-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ)) := by
      rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        have hdiv : (k + k) / 2 = k := by omega
        simp only [hev, ↓reduceIte, hdiv]
        rw [show k + k = 2 * k by omega, hS_even k]
        ring
      · have hodd : ¬ Even (2 * k + 1) := by
          rintro ⟨j, hj⟩; omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hodd, ↓reduceIte, hdiv]
        have hIcc : Finset.Icc (-(2 * (k : ℤ) + 1)) (2 * (k : ℤ) + 1) =
            insert (-(2 * (k : ℤ) + 1))
              (insert (2 * (k : ℤ) + 1) (Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ)))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hS1 : S (2 * k + 1) = S (2 * k) +
            (-1 : ℂ) ^ (-(2 * (k : ℤ) + 1)) / ((t : ℂ) + (-(2 * (k : ℤ) + 1) : ℂ)) +
            (-1 : ℂ) ^ (2 * (k : ℤ) + 1) / ((t : ℂ) + ((2 * (k : ℤ) + 1 : ℤ) : ℂ)) := by
          dsimp [S]
          push_cast
          rw [hIcc, Finset.sum_insert, Finset.sum_insert]
          · push_cast; ring
          · simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hS1, hS_even k]
        push_cast
        ring
    have hM_sub_pos : 0 < (M : ℝ) - |t| := by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hε]
    have hinv_le : ∀ z : ℤ, (M : ℝ) ≤ |(z : ℝ)| →
        ‖(1 : ℂ) / ((t : ℂ) + (z : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ := by
      intro z hz
      rw [one_div, norm_inv, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
      have hge : (M : ℝ) - |t| ≤ |t + (z : ℝ)| := by
        have htri : |(z : ℝ)| ≤ |t + (z : ℝ)| + |t| := by
          calc
            |(z : ℝ)| = |(t + (z : ℝ)) + (-t)| := by ring_nf
            _ ≤ |t + (z : ℝ)| + |-t| := abs_add_le _ _
            _ = |t + (z : ℝ)| + |t| := by rw [abs_neg]
        linarith
      exact inv_anti₀ hM_sub_pos hge
    have hterm_le : ∀ (sgn z : ℤ), (M : ℝ) ≤ |(z : ℝ)| →
        ‖(-1 : ℂ) ^ sgn / ((t : ℂ) + (z : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ := by
      intro sgn z hz
      have h1 : ‖(-1 : ℂ) ^ sgn‖ = 1 := by
        rcases Int.even_or_odd sgn with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [← two_mul, zpow_mul]; norm_num
        · rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
      rw [norm_div, h1, ← one_div]
      simpa using hinv_le z hz
    have hz1 : (M : ℝ) ≤ |((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ)| := by
      have hle : (M : ℤ) ≤ 2 * ((M / 2 : ℕ) : ℤ) + 1 := by omega
      have : (M : ℝ) ≤ ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast hle
      exact this.trans (le_abs_self _)
    have hz2 : (M : ℝ) ≤ |(-(M : ℤ) : ℝ)| := by
      push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    have hz3 : (M : ℝ) ≤ |((M : ℤ) : ℝ)| := by
      push_cast; exact le_abs_self _
    have hnorm3 : ‖S M - T (M / 2)‖ ≤ 3 * ((M : ℝ) - |t|)⁻¹ := by
      rw [hsub_eq]
      split_ifs
      · calc
          ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ :=
            hinv_le _ hz1
          _ ≤ 3 * ((M : ℝ) - |t|)⁻¹ := by
            have := inv_nonneg.mpr hM_sub_pos.le
            linarith
      · have hb1 := hinv_le _ hz1
        have hb2 := hterm_le (-(M : ℤ)) (-(M : ℤ)) hz2
        have hb3 := hterm_le (M : ℤ) (M : ℤ) hz3
        calc
          ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
              (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ)) +
              (-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖
              ≤ ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
                  (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ))‖ +
                ‖(-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))‖ +
                  ‖(-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ))‖) +
                ‖(-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖ :=
                add_le_add (norm_add_le _ _) (le_refl _)
          _ ≤ ((M : ℝ) - |t|)⁻¹ + ((M : ℝ) - |t|)⁻¹ + ((M : ℝ) - |t|)⁻¹ :=
                add_le_add (add_le_add hb1 hb2) hb3
          _ = 3 * ((M : ℝ) - |t|)⁻¹ := by ring
    have hlt3 : 3 * ((M : ℝ) - |t|)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hM_sub_pos]
      have : 3 / ε < (M : ℝ) - |t| := by linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp this
    exact hnorm3.trans_lt hlt3
  have hhalf_tendsto : Filter.Tendsto (fun M : ℕ => M / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun M hM => Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)⟩
  have hmain := (hT_tendsto.comp hhalf_tendsto).add hdiff_bound
  simp only [add_zero] at hmain
  refine hmain.congr fun M => ?_
  dsimp [S]
  ring

private theorem sin_add_int_mul_pi_eq (x : ℝ) (m : ℤ) :
    Real.sin (x + (m : ℝ) * Real.pi) = ((-1 : ℝ) ^ m) * Real.sin x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hrew : x + ((k : ℝ) + 1) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi := by ring
    rw [hrew, Real.sin_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have hrew : x + (-(k : ℝ) - 1) * Real.pi = (x + (-(k : ℝ)) * Real.pi) - Real.pi := by ring
    rw [hrew, Real.sin_sub_pi, ih, zpow_sub₀ (by norm_num), zpow_one]
    ring

private theorem tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sin_shift_ratio (a b_star : ℂ) (m n : ℤ) (s : ℝ) (hs : s ≠ 0) :
    ((-1 : ℂ) ^ m * a) * ((-1 : ℂ) ^ n * b_star) / (s : ℂ) =
      a * b_star / ((-1 : ℂ) ^ (m - n) * (s : ℂ)) := by
  have hsgn : (-1 : ℂ) ^ m * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (m - n) := by
    rw [zpow_sub₀ (by norm_num), div_eq_mul_inv, ← zpow_neg, zpow_neg_one_pow_neg]
  have hsq : ((-1 : ℂ) ^ (m - n)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      show ((-1 : ℂ) ^ ((2 : ℕ) : ℤ)) = 1 by norm_num, one_zpow]
  have hnz : (-1 : ℂ) ^ (m - n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  field_simp [hnz, hsC]
  calc
    (-1 : ℂ) ^ m * a * (-1 : ℂ) ^ n * b_star * (-1 : ℂ) ^ (m - n)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) * (-1 : ℂ) ^ (m - n) * (a * b_star) := by ring
    _ = ((-1 : ℂ) ^ (m - n)) ^ 2 * (a * b_star) := by rw [hsgn]; ring
    _ = a * b_star := by rw [hsq, one_mul]

/-- Cesàro periodization of the alternating reciprocal kernel, using symmetric integer translates. -/
noncomputable def periodizedHilbertKernel (K : ℕ) (x : ℝ) : ℂ :=
  ((2*K+1:ℕ):ℂ)⁻¹ * ∑m∈Finset.Icc (-(K:ℤ)) (K:ℤ),∑n∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    (-1:ℂ)^(m-n)/((x:ℂ)+((m-n:ℤ):ℂ))

/-- The periodized real Hilbert kernel converges to π times the cosecant kernel. -/
theorem tendsto_periodizedHilbertKernel {x : ℝ} (hx : ∀k : ℤ, x≠(k:ℝ)) :
    Filter.Tendsto (fun K => periodizedHilbertKernel K x) Filter.atTop
      (𝓝 ((Real.pi/Real.sin (Real.pi*x):ℝ):ℂ)) := by
  apply (cesaro_tendsto_complex (tendsto_sum_neg_one_pow_div hx)).congr
  intro K
  unfold periodizedHilbertKernel
  congr 1
  exact (sum_Icc_sub_eq_cesaro (fun m => (-1:ℂ)^m/((x:ℂ)+(m:ℂ))) K).symm

/-- At zero the finite periodized kernel vanishes by interchange of its two translates. -/
theorem periodizedHilbertKernel_zero (K : ℕ) : periodizedHilbertKernel K 0=0 := by
  let S := Finset.Icc (-(K:ℤ)) (K:ℤ)
  let f (m n : ℤ) := (-1:ℂ)^(m-n)/((m-n:ℤ):ℂ)
  have hf (m n : ℤ) : f n m= -f m n := by
    dsimp only [f]
    rw [←neg_sub m n,zpow_neg_one_pow_neg,Int.cast_neg,div_neg]
  have H : ∑m∈S,∑n∈S,f m n = -(∑m∈S,∑n∈S,f m n) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => hf n m
  have hz : ∑m∈S,∑n∈S,f m n=0 := by linear_combination (norm := ring_nf) H/2
  simpa [periodizedHilbertKernel,S,f] using congrArg (((2*K+1:ℕ):ℂ)⁻¹*·) hz

/-- **Hilbert's Inequality Modulo 1 (`sin (π x)` kernel)**:
for any finite `δ`-well-spaced family `α : κ → ℝ` mod `1` (`0 < δ ≤ 1`) and `u : κ → ℂ`,
`‖∑ r ∈ J, ∑ s ∈ J, (if r = s then 0 else u r * star (u s) / sin (π * (α r - α s)))‖ ≤ δ⁻¹ * ∑ r ∈ J, ‖u r‖ ^ 2`. -/
theorem hilbert_inequality_sin_pi {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (u : κ → ℂ) :
    ‖∑ r ∈ J, ∑ s ∈ J,
        (if r = s then (0 : ℂ) else u r * star (u s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))‖ ≤
      δ⁻¹ * ∑ r ∈ J, ‖u r‖ ^ 2 := by
  have hδ0 : 0 < δ := hws.1
  by_cases hJ_empty : J.card = 0
  · rw [Finset.card_eq_zero.mp hJ_empty]
    simp
  have hR_pos : 0 < J.card := Nat.pos_of_ne_zero hJ_empty
  let R : ℕ := J.card
  have hfract_inj : Set.InjOn (fun r => Int.fract (α r)) (J : Set κ) := by
    intro r hr s hs heq
    by_contra hrs
    have hsp := hws.2.2 r hr s hs hrs
    have hsub : α r - α s = ((⌊α r⌋ - ⌊α s⌋ : ℤ) : ℝ) := by
      have hr' := Int.floor_add_fract (α r)
      have hs' := Int.floor_add_fract (α s)
      push_cast
      linarith
    have hzero : distToInt (α r - α s) = 0 := by
      rw [hsub, ← zero_add (((⌊α r⌋ - ⌊α s⌋ : ℤ) : ℝ)), distToInt_add_intCast]
      simp [distToInt]
    linarith
  let Sfrac : Finset ℝ := J.image (fun r => Int.fract (α r))
  have hSfrac_card : Sfrac.card = R := Finset.card_image_of_injOn hfract_inj
  let y : Fin R → ℝ := fun i => Sfrac.orderEmbOfFin hSfrac_card i
  have hy_mem : ∀ i : Fin R, y i ∈ Sfrac := fun i => Sfrac.orderEmbOfFin_mem hSfrac_card i
  have hy_strict : StrictMono y := fun _ _ hij => (Sfrac.orderEmbOfFin hSfrac_card).strictMono hij
  have hchoose : ∀ i : Fin R, ∃ r ∈ J, Int.fract (α r) = y i := by
    intro i
    exact Finset.mem_image.mp (hy_mem i)
  let σfun : Fin R → κ := fun i => (hchoose i).choose
  have hσ_mem : ∀ i : Fin R, σfun i ∈ J := fun i => (hchoose i).choose_spec.1
  have hσ_eq : ∀ i : Fin R, Int.fract (α (σfun i)) = y i := fun i => (hchoose i).choose_spec.2
  have hσ_inj : Function.Injective σfun := by
    intro i j hij
    apply (Sfrac.orderEmbOfFin hSfrac_card).injective
    change y i = y j
    rw [← hσ_eq i, ← hσ_eq j, hij]
  have hσ_bij : ∀ r ∈ J, ∃ i : Fin R, σfun i = r := by
    have himg : (Finset.univ.image σfun) = J := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        exact hσ_mem i
      · rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin]
    intro r hr
    rw [← himg, Finset.mem_image] at hr
    rcases hr with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hy_nonneg : ∀ i : Fin R, 0 ≤ y i := fun i => by rw [← hσ_eq i]; exact Int.fract_nonneg _
  have hy_lt_one : ∀ i : Fin R, y i < 1 := fun i => by rw [← hσ_eq i]; exact Int.fract_lt_one _
  have hy_diff_bounds : ∀ i j : Fin R, i < j →
      δ ≤ y j - y i ∧ δ ≤ 1 - (y j - y i) := by
    intro i j hij
    have hne : σfun i ≠ σfun j := fun h => hij.ne (hσ_inj h)
    have hsp := hws.2.2 (σfun j) (hσ_mem j) (σfun i) (hσ_mem i) hne.symm
    have hdist_eq : distToInt (y j - y i) = distToInt (α (σfun j) - α (σfun i)) := by
      have hrew : α (σfun j) - α (σfun i) =
          (y j - y i) + ((⌊α (σfun j)⌋ - ⌊α (σfun i)⌋ : ℤ) : ℝ) := by
        have h1 := Int.floor_add_fract (α (σfun j))
        have h2 := Int.floor_add_fract (α (σfun i))
        rw [hσ_eq j] at h1
        rw [hσ_eq i] at h2
        push_cast
        linarith
      rw [hrew, distToInt_add_intCast]
    have hlo : 0 < y j - y i := sub_pos.mpr (hy_strict hij)
    have hhi : y j - y i < 1 := by linarith [hy_nonneg i, hy_lt_one j]
    have hmin1 : distToInt (y j - y i) ≤ y j - y i := by
      have := distToInt_le_abs_sub (y j - y i) 0
      simpa [abs_of_pos hlo] using this
    have hmin2 : distToInt (y j - y i) ≤ 1 - (y j - y i) := by
      have := distToInt_le_abs_sub (y j - y i) (1 : ℤ)
      have habs : |(y j - y i) - ((1 : ℤ) : ℝ)| = 1 - (y j - y i) := by
        push_cast
        rw [abs_of_nonpos (by linarith)]
        ring
      rwa [habs] at this
    rw [← hdist_eq] at hsp
    exact ⟨hsp.trans hmin1, hsp.trans hmin2⟩
  let u' : Fin R → ℂ := fun i => ((-1 : ℂ) ^ (⌊α (σfun i)⌋)) * u (σfun i)
  have hu'_norm : ∀ i : Fin R, ‖u' i‖ = ‖u (σfun i)‖ := fun i => by
    dsimp [u']
    have h1 : ‖(-1 : ℂ) ^ (⌊α (σfun i)⌋)‖ = 1 := by
      rcases Int.even_or_odd (⌊α (σfun i)⌋) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
    rw [norm_mul, h1, one_mul]
  have hsum_norm_u : ∑ i : Fin R, ‖u' i‖ ^ 2 = ∑ r ∈ J, ‖u r‖ ^ 2 := by
    have heq : ∑ i : Fin R, ‖u (σfun i)‖ ^ 2 = ∑ r ∈ J, ‖u r‖ ^ 2 := by
      refine Finset.sum_bij (fun i _ => σfun i) (fun i _ => hσ_mem i)
        (fun i₁ _ i₂ _ h => hσ_inj h) (fun r hr => ?_) (fun i _ => rfl)
      obtain ⟨i, hi⟩ := hσ_bij r hr
      exact ⟨i, Finset.mem_univ i, hi⟩
    simpa [hu'_norm] using heq
  have hsum_rewrite :
      ∑ i : Fin R, ∑ j : Fin R,
        (if i = j then (0 : ℂ) else u' i * star (u' j) / ((Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ)) =
      ∑ r ∈ J, ∑ s ∈ J,
        (if r = s then (0 : ℂ) else u r * star (u s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) := by
    refine Finset.sum_bij (fun i _ => σfun i) (fun i _ => hσ_mem i)
      (fun i₁ _ i₂ _ h => hσ_inj h) (fun r hr => ?_) (fun i _ => ?_)
    · obtain ⟨i, hi⟩ := hσ_bij r hr
      exact ⟨i, Finset.mem_univ i, hi⟩
    · refine Finset.sum_bij (fun j _ => σfun j) (fun j _ => hσ_mem j)
        (fun j₁ _ j₂ _ h => hσ_inj h) (fun s hs => ?_) (fun j _ => ?_)
      · obtain ⟨j, hj⟩ := hσ_bij s hs
        exact ⟨j, Finset.mem_univ j, hj⟩
      · by_cases hij : i = j
        · subst hij
          simp
        · have hne : σfun i ≠ σfun j := fun h => hij (hσ_inj h)
          simp only [hij, hne, ↓reduceIte]
          have hsin_eq : Real.sin (Real.pi * (α (σfun i) - α (σfun j))) =
              ((-1 : ℝ) ^ (⌊α (σfun i)⌋ - ⌊α (σfun j)⌋)) * Real.sin (Real.pi * (y i - y j)) := by
            have h1 := Int.floor_add_fract (α (σfun i))
            have h2 := Int.floor_add_fract (α (σfun j))
            rw [hσ_eq i] at h1
            rw [hσ_eq j] at h2
            have hsub_α : α (σfun i) - α (σfun j) =
                (y i - y j) + ((⌊α (σfun i)⌋ - ⌊α (σfun j)⌋ : ℤ) : ℝ) := by
              conv_lhs => rw [← h1, ← h2]
              push_cast; ring
            rw [hsub_α, mul_add, mul_comm Real.pi ((⌊α (σfun i)⌋ - ⌊α (σfun j)⌋ : ℤ) : ℝ),
              sin_add_int_mul_pi_eq]
          have hsin_nz : Real.sin (Real.pi * (y i - y j)) ≠ 0 := by
            intro h0
            rw [Real.sin_eq_zero_iff] at h0
            obtain ⟨k, hk⟩ := h0
            have hyk : y i - y j = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hy0 : 0 < y j - y i := sub_pos.mpr (hy_strict hlt)
              have hy1 : y j - y i < 1 := by linarith [hy_nonneg i, hy_lt_one j]
              have hk1 : y j - y i = ((-k : ℤ) : ℝ) := by push_cast; linarith
              have hk_pos : (0 : ℝ) < ((-k : ℤ) : ℝ) := by linarith
              have hk_lt1 : ((-k : ℤ) : ℝ) < 1 := by linarith
              have hkZ_pos : (0 : ℤ) < -k := by exact_mod_cast hk_pos
              have hkZ_lt1 : -k < 1 := by exact_mod_cast hk_lt1
              omega
            · have hy0 : 0 < y i - y j := sub_pos.mpr (hy_strict hgt)
              have hy1 : y i - y j < 1 := by linarith [hy_nonneg j, hy_lt_one i]
              have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
              have hk_lt1 : (k : ℝ) < 1 := by linarith
              have hkZ_pos : (0 : ℤ) < k := by exact_mod_cast hk_pos
              have hkZ_lt1 : k < 1 := by exact_mod_cast hk_lt1
              omega
          have hu'_i : u' i = (-1 : ℂ) ^ (⌊α (σfun i)⌋) * u (σfun i) := rfl
          have hstar_mul : star (u' j) = (-1 : ℂ) ^ (⌊α (σfun j)⌋) * star (u (σfun j)) := by
            dsimp [u']
            simp only [map_mul, map_zpow₀, map_neg, map_one]
          have hsinC : ((Real.sin (Real.pi * (α (σfun i) - α (σfun j))) : ℝ) : ℂ) =
              (-1 : ℂ) ^ (⌊α (σfun i)⌋ - ⌊α (σfun j)⌋) *
                ((Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ) := by
            rw [hsin_eq, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
          rw [hsinC, hstar_mul, hu'_i]
          exact sin_shift_ratio (u (σfun i)) (star (u (σfun j))) ⌊α (σfun i)⌋ ⌊α (σfun j)⌋
            (Real.sin (Real.pi * (y i - y j))) hsin_nz
  have hy_nonint : ∀ i j : Fin R, i ≠ j → ∀ k : ℤ, (y i - y j) ≠ (k : ℝ) := by
    intro i j hij k hk
    have hsp := hws.2.2 (σfun i) (hσ_mem i) (σfun j) (hσ_mem j) (fun h => hij (hσ_inj h))
    have hdist0 : distToInt (α (σfun i) - α (σfun j)) = 0 := by
      have hrew : α (σfun i) - α (σfun j) =
          ((k + ⌊α (σfun i)⌋ - ⌊α (σfun j)⌋ : ℤ) : ℝ) := by
        have h1 := Int.floor_add_fract (α (σfun i))
        have h2 := Int.floor_add_fract (α (σfun j))
        rw [hσ_eq i] at h1
        rw [hσ_eq j] at h2
        push_cast
        linarith
      rw [hrew]
      simp [distToInt]
    linarith
  let F : ℕ → ℂ := fun K =>
    ∑ i : Fin R, ∑ j : Fin R,
      if i = j then (0 : ℂ) else
        u' i * star (u' j) *
          ((((2 * K + 1 : ℕ) : ℂ))⁻¹ *
            ∑ k1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              ∑ k2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (-1 : ℂ) ^ (k1 - k2) / (((y i - y j : ℝ) : ℂ) + ((k1 - k2 : ℤ) : ℂ)))
  have hF_bd : ∀ K : ℕ, ‖F K‖ ≤ Real.pi * δ⁻¹ * ∑ r ∈ J, ‖u r‖ ^ 2 := by
    intro K
    let M : ℕ := 2 * K + 1
    have hM_pos : 0 < M := by dsimp [M]; omega
    let xK : Fin (M * R) → ℝ := fun p =>
      let q := finProdFinEquiv.symm p
      y q.2 + (((q.1 : ℤ) - (K : ℤ)) : ℝ)
    let vK : Fin (M * R) → ℂ := fun p =>
      let q := finProdFinEquiv.symm p
      ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * (-1 : ℂ) ^ ((q.1 : ℤ) - (K : ℤ)) * u' q.2
    have hxK_spaced : ∀ p1 p2 : Fin (M * R), p1 < p2 → δ ≤ xK p2 - xK p1 := by
      intro p1 p2 hp
      let q1 := finProdFinEquiv.symm p1
      let q2 := finProdFinEquiv.symm p2
      have hidx1 : (p1 : ℕ) = (q1.1 : ℕ) * R + (q1.2 : ℕ) := by
        rw [← finProdFinEquiv.apply_symm_apply p1]
        change (q1.2 : ℕ) + R * (q1.1 : ℕ) = (q1.1 : ℕ) * R + (q1.2 : ℕ)
        ring
      have hidx2 : (p2 : ℕ) = (q2.1 : ℕ) * R + (q2.2 : ℕ) := by
        rw [← finProdFinEquiv.apply_symm_apply p2]
        change (q2.2 : ℕ) + R * (q2.1 : ℕ) = (q2.1 : ℕ) * R + (q2.2 : ℕ)
        ring
      have hlt_nat : (q1.1 : ℕ) * R + (q1.2 : ℕ) < (q2.1 : ℕ) * R + (q2.2 : ℕ) := by
        rw [← hidx1, ← hidx2]
        exact hp
      have hq1_le : (q1.1 : ℕ) ≤ q2.1 := by
        by_contra hgt
        have : (q2.1 : ℕ) + 1 ≤ q1.1 := by omega
        have h1 : (q2.1 : ℕ) * R + (q2.2 : ℕ) < ((q2.1 : ℕ) + 1) * R := by
          have := q2.2.isLt; nlinarith
        have h2 : ((q2.1 : ℕ) + 1) * R ≤ (q1.1 : ℕ) * R + (q1.2 : ℕ) := by nlinarith
        omega
      rcases eq_or_lt_of_le hq1_le with hq1_eq | hq1_lt
      · have hq2_lt : q1.2 < q2.2 := by
          have hlt2 : (q1.2 : ℕ) < (q2.2 : ℕ) := by
            rw [hq1_eq] at hlt_nat
            exact Nat.lt_of_add_lt_add_left hlt_nat
          exact hlt2
        have hsub : xK p2 - xK p1 = y q2.2 - y q1.2 := by
          dsimp [xK, q1, q2]
          rw [hq1_eq]
          ring
        rw [hsub]
        exact (hy_diff_bounds q1.2 q2.2 hq2_lt).1
      · have hdiff_k : (1 : ℝ) ≤ (((q2.1 : ℤ) - (K : ℤ) : ℝ) - ((q1.1 : ℤ) - (K : ℤ) : ℝ)) := by
          have hk : (1 : ℤ) ≤ (q2.1 : ℤ) - (q1.1 : ℤ) := by omega
          have : (1 : ℝ) ≤ ((q2.1 : ℤ) - (q1.1 : ℤ) : ℝ) := by exact_mod_cast hk
          push_cast at this ⊢
          linarith
        have hgap : δ ≤ 1 - (y q1.2 - y q2.2) := by
          by_cases h0 : q2.2 < q1.2
          · exact (hy_diff_bounds q2.2 q1.2 h0).2
          · have hge : y q1.2 ≤ y q2.2 := hy_strict.monotone (le_of_not_gt h0)
            have hδ1 : δ ≤ 1 := hws.2.1
            linarith
        have hsub : xK p2 - xK p1 =
            (y q2.2 - y q1.2) + (((q2.1 : ℤ) - (K : ℤ) : ℝ) - ((q1.1 : ℤ) - (K : ℤ) : ℝ)) := by
          dsimp [xK, q1, q2]
          ring
        linarith
    have hvK_norm_sq : ∑ p : Fin (M * R), ‖vK p‖ ^ 2 = ∑ r ∈ J, ‖u r‖ ^ 2 := by
      have heq1 : ∑ p : Fin (M * R), ‖vK p‖ ^ 2 =
          ∑ q : Fin M × Fin R, ‖vK (finProdFinEquiv q)‖ ^ 2 := by
        rw [← Equiv.sum_comp finProdFinEquiv]
      rw [heq1, Fintype.sum_prod_type]
      have hterm : ∀ k : Fin M, ∀ i : Fin R,
          ‖vK (finProdFinEquiv (k, i))‖ ^ 2 = (M : ℝ)⁻¹ * ‖u' i‖ ^ 2 := by
        intro k i
        dsimp [vK]
        rw [Equiv.symm_apply_apply]
        have hs1 : ‖(-1 : ℂ) ^ ((k : ℤ) - (K : ℤ))‖ = 1 := by
          rcases Int.even_or_odd ((k : ℤ) - (K : ℤ)) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, ← two_mul, zpow_mul]; norm_num
          · rw [hm, zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hs1, mul_one, mul_pow, inv_pow, Real.sq_sqrt (by exact_mod_cast hM_pos.le)]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hM_nz : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hM_nz, one_mul, hsum_norm_u]
    have hF_eq :
        ∑ p1 : Fin (M * R), ∑ p2 : Fin (M * R),
          (if p1 = p2 then (0 : ℂ) else vK p1 * star (vK p2) / ((xK p1 - xK p2 : ℝ) : ℂ)) =
        F K := by
      have hrew1 :
          ∑ p1 : Fin (M * R), ∑ p2 : Fin (M * R),
            (if p1 = p2 then (0 : ℂ) else vK p1 * star (vK p2) / ((xK p1 - xK p2 : ℝ) : ℂ)) =
          ∑ q1 : Fin M × Fin R, ∑ q2 : Fin M × Fin R,
            (if q1 = q2 then (0 : ℂ) else
              vK (finProdFinEquiv q1) * star (vK (finProdFinEquiv q2)) /
                ((xK (finProdFinEquiv q1) - xK (finProdFinEquiv q2) : ℝ) : ℂ)) := by
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun q2 _ => ?_
        simp
      rw [hrew1, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hswap :
          (∑ i : Fin R, ∑ k1 : Fin M, ∑ k2 : Fin M, ∑ j : Fin R,
            (if (k1, i) = (k2, j) then (0 : ℂ) else
              vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
                ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ))) =
          ∑ i : Fin R, ∑ j : Fin R, ∑ k1 : Fin M, ∑ k2 : Fin M,
            (if (k1, i) = (k2, j) then (0 : ℂ) else
              vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
                ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        trans ∑ k1 : Fin M, ∑ j : Fin R, ∑ k2 : Fin M,
          (if (k1, i) = (k2, j) then (0 : ℂ) else
            vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
              ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ))
        · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap]
      dsimp [F]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hterm_val : ∀ k1 k2 : Fin M, (k1, i) ≠ (k2, j) →
          vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
              ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ) =
            (((M : ℝ) : ℂ))⁻¹ * (u' i * star (u' j)) *
              ((-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ))) := by
        intro k1 k2 _
        have hsqrt' : ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) =
            (((M : ℝ) : ℂ))⁻¹ := by
          rw [← Complex.ofReal_mul, ← sq, inv_pow,
            Real.sq_sqrt (by exact_mod_cast hM_pos.le), Complex.ofReal_inv]
        have hs_inv : starRingEnd ℂ ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) = ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) := by
          simp
        have hs2 : starRingEnd ℂ ((-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ))) = (-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ)) := by
          simp
        have hpow : (-1 : ℂ) ^ ((k1 : ℤ) - (K : ℤ)) * (-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ)) =
            (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) := by
          rw [← zpow_neg_one_pow_neg ((k2 : ℤ) - (K : ℤ)), ← zpow_add₀ (by norm_num),
            ← sub_eq_add_neg]
        have hv1 : vK (finProdFinEquiv (k1, i)) =
            ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * (-1 : ℂ) ^ ((k1 : ℤ) - (K : ℤ)) * u' i := by
          dsimp [vK]
          rw [Equiv.symm_apply_apply]
        have hv2 : star (vK (finProdFinEquiv (k2, j))) =
            ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * (-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ)) * star (u' j) := by
          dsimp [vK]
          rw [Equiv.symm_apply_apply]
          simp only [map_mul, hs_inv, hs2]
        have hx12 : ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ) =
            (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)) := by
          dsimp [xK]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          dsimp only
          rw [show (y i + ((k1 : ℤ) - (K : ℤ) : ℝ) - (y j + ((k2 : ℤ) - (K : ℤ) : ℝ))) =
              (y i - y j) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℝ) by
            push_cast; ring, Complex.ofReal_add, Complex.ofReal_intCast]
        rw [hv1, hv2, hx12]
        have hstep1 :
            ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * (-1 : ℂ) ^ ((k1 : ℤ) - (K : ℤ)) * u' i *
                (((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * (-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ)) * star (u' j)) =
              (((((Real.sqrt M)⁻¹ : ℝ)) : ℂ) * ((((Real.sqrt M)⁻¹ : ℝ)) : ℂ)) *
                ((-1 : ℂ) ^ ((k1 : ℤ) - (K : ℤ)) * (-1 : ℂ) ^ ((k2 : ℤ) - (K : ℤ))) *
                (u' i * star (u' j)) := by ring
        rw [hstep1, hsqrt', hpow]
        ring
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have hdiag_zero :
            (∑ k1 : Fin M, ∑ k2 : Fin M,
              (if (k1, i) = (k2, i) then (0 : ℂ) else
                vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, i))) /
                  ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, i)) : ℝ) : ℂ))) = 0 := by
          have hrew : ∀ k1 k2 : Fin M,
              (if (k1, i) = (k2, i) then (0 : ℂ) else
                vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, i))) /
                  ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, i)) : ℝ) : ℂ)) =
              (((M : ℝ) : ℂ))⁻¹ * (u' i * star (u' i)) *
                (if k1 = k2 then (0 : ℂ) else
                  (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                    ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)) := by
            intro k1 k2
            by_cases hk : k1 = k2
            · simp [hk]
            · have hne : (k1, i) ≠ (k2, i) := by simp [hk]
              simp only [hk, hne, ↓reduceIte]
              rw [hterm_val k1 k2 hne, sub_self, Complex.ofReal_zero, zero_add]
          have hantisym :
              (∑ k1 : Fin M, ∑ k2 : Fin M,
                if k1 = k2 then (0 : ℂ) else
                  (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                    ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)) = 0 := by
            have hneg_sum : ∀ S : ℂ, S = -S → S = 0 := fun S hS => by
              have h2 : (2 : ℂ) * S = 0 := by linear_combination hS
              exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
            apply hneg_sum
            calc
              (∑ k1 : Fin M, ∑ k2 : Fin M,
                if k1 = k2 then (0 : ℂ) else
                  (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                    ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ))
                  = ∑ k2 : Fin M, ∑ k1 : Fin M,
                      if k1 = k2 then (0 : ℂ) else
                        (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                          ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ) := Finset.sum_comm
              _ = -∑ k2 : Fin M, ∑ k1 : Fin M,
                      if k2 = k1 then (0 : ℂ) else
                        (-1 : ℂ) ^ (((k2 : ℤ) - (K : ℤ)) - ((k1 : ℤ) - (K : ℤ))) /
                          ((((k2 : ℤ) - (K : ℤ)) - ((k1 : ℤ) - (K : ℤ)) : ℤ) : ℂ) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun k2 _ => ?_
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun k1 _ => ?_
                    by_cases hk : k1 = k2
                    · simp [hk]
                    · simp only [hk, Ne.symm hk, ↓reduceIte]
                      have hp : (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) =
                          (-1 : ℂ) ^ (((k2 : ℤ) - (K : ℤ)) - ((k1 : ℤ) - (K : ℤ))) := by
                        rw [show ((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) =
                            -(((k2 : ℤ) - (K : ℤ)) - ((k1 : ℤ) - (K : ℤ))) by ring,
                          zpow_neg_one_pow_neg]
                      have hd : ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ) =
                          -((((k2 : ℤ) - (K : ℤ)) - ((k1 : ℤ) - (K : ℤ)) : ℤ) : ℂ) := by
                        push_cast; ring
                      rw [hp, hd, div_neg]
          calc
            ∑ k1 : Fin M, ∑ k2 : Fin M,
                (if (k1, i) = (k2, i) then (0 : ℂ) else
                  vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, i))) /
                    ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, i)) : ℝ) : ℂ))
                = ∑ k1 : Fin M, ∑ k2 : Fin M,
                    (((M : ℝ) : ℂ))⁻¹ * (u' i * star (u' i)) *
                      (if k1 = k2 then (0 : ℂ) else
                        (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                          ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)) :=
                    Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => hrew k1 k2
            _ = (((M : ℝ) : ℂ))⁻¹ * (u' i * star (u' i)) *
                  ∑ k1 : Fin M, ∑ k2 : Fin M,
                    (if k1 = k2 then (0 : ℂ) else
                      (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                        ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum]
            _ = 0 := by rw [hantisym, mul_zero]
        exact hdiag_zero
      · simp only [hij, ↓reduceIte]
        have hrew : ∀ k1 k2 : Fin M,
            (if (k1, i) = (k2, j) then (0 : ℂ) else
              vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
                ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ)) =
            u' i * star (u' j) * ((((M : ℝ) : ℂ))⁻¹ *
              ((-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)))) := by
          intro k1 k2
          have hne : (k1, i) ≠ (k2, j) := fun h => hij (congrArg Prod.snd h)
          simp only [hne, ↓reduceIte]
          rw [hterm_val k1 k2 hne]
          ring
        have hLHS_pull :
            (∑ k1 : Fin M, ∑ k2 : Fin M,
              (if (k1, i) = (k2, j) then (0 : ℂ) else
                vK (finProdFinEquiv (k1, i)) * star (vK (finProdFinEquiv (k2, j))) /
                  ((xK (finProdFinEquiv (k1, i)) - xK (finProdFinEquiv (k2, j)) : ℝ) : ℂ))) =
              u' i * star (u' j) * ((((M : ℝ) : ℂ))⁻¹ *
                ∑ k1 : Fin M, ∑ k2 : Fin M,
                  (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                    (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ))) := by
          trans ∑ k1 : Fin M, ∑ k2 : Fin M,
              (u' i * star (u' j) * ((((M : ℝ) : ℂ))⁻¹ *
                ((-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                  (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ)))))
          · exact Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => hrew k1 k2
          · rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k2 _ => ?_
            exact (mul_assoc (u' i * star (u' j)) _ _).symm
        have hsum_k1 :
            (∑ k1 : Fin (2 * K + 1), ∑ k2 : Fin (2 * K + 1),
              (-1 : ℂ) ^ (((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ))) /
                (((y i - y j : ℝ) : ℂ) + ((((k1 : ℤ) - (K : ℤ)) - ((k2 : ℤ) - (K : ℤ)) : ℤ) : ℂ))) =
            ∑ z1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              ∑ z2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (-1 : ℂ) ^ (z1 - z2) / (((y i - y j : ℝ) : ℂ) + ((z1 - z2 : ℤ) : ℂ)) := by
          refine Finset.sum_bij (fun k1 _ => (k1 : ℤ) - (K : ℤ)) ?_ ?_ ?_ ?_
          · intro k1 _; rw [Finset.mem_Icc]; omega
          · intro a1 _ a2 _ h; ext; omega
          · intro z1 hz1
            rw [Finset.mem_Icc] at hz1
            refine ⟨⟨(z1 + K).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp
            rw [Int.toNat_of_nonneg (by omega)]
            ring
          · intro k1 _
            refine Finset.sum_bij (fun k2 _ => (k2 : ℤ) - (K : ℤ)) ?_ ?_ ?_ ?_
            · intro k2 _; rw [Finset.mem_Icc]; omega
            · intro a1 _ a2 _ h; ext; omega
            · intro z2 hz2
              rw [Finset.mem_Icc] at hz2
              refine ⟨⟨(z2 + K).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp
              rw [Int.toNat_of_nonneg (by omega)]
              ring
            · intro k2 _; rfl
        refine hLHS_pull.trans ?_
        dsimp [M]
        rw [hsum_k1]
    have hhilb := hilbert_inequality_real hδ0 hxK_spaced vK
    rw [hF_eq, hvK_norm_sq] at hhilb
    exact hhilb
  have hF_tendsto : Filter.Tendsto F Filter.atTop
      (𝓝 ((Real.pi : ℂ) * ∑ i : Fin R, ∑ j : Fin R,
        (if i = j then (0 : ℂ) else
          u' i * star (u' j) / ((Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ)))) := by
    have hrew_target :
        ((Real.pi : ℂ) * ∑ i : Fin R, ∑ j : Fin R,
          (if i = j then (0 : ℂ) else
            u' i * star (u' j) / ((Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ))) =
        ∑ i : Fin R, ∑ j : Fin R,
          (if i = j then (0 : ℂ) else
            u' i * star (u' j) * ((Real.pi / Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, Complex.ofReal_div]
        ring
    rw [hrew_target]
    refine tendsto_finset_sum_complex Finset.univ fun i _ =>
      tendsto_finset_sum_complex Finset.univ fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      exact tendsto_const_nhds
    · simp only [hij, ↓reduceIte]
      exact (tendsto_periodizedHilbertKernel (hy_nonint i j hij)).const_mul (u' i * star (u' j))
  have hnorm_lim : ‖(Real.pi : ℂ) * ∑ i : Fin R, ∑ j : Fin R,
      (if i = j then (0 : ℂ) else
        u' i * star (u' j) / ((Real.sin (Real.pi * (y i - y j)) : ℝ) : ℂ))‖ ≤
      Real.pi * δ⁻¹ * ∑ r ∈ J, ‖u r‖ ^ 2 := by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hF_tendsto) ?_
    exact Filter.Eventually.of_forall hF_bd
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hsum_rewrite] at hnorm_lim
  rw [mul_assoc Real.pi δ⁻¹] at hnorm_lim
  exact le_of_mul_le_mul_left hnorm_lim Real.pi_pos

private theorem e_half_sub_neg_half (θ : ℝ) :
    e (θ / 2) - e (-(θ / 2)) = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
  dsimp [e]
  have h1 : 2 * (Real.pi : ℂ) * ((θ / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * ((-(θ / 2) : ℝ) : ℂ) * Complex.I =
      -((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  have hsin : Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
      (Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin]
  have hsinR : Complex.sin ((Real.pi * θ : ℝ) : ℂ) = ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]
  rw [hsinR] at hsin
  calc
    Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I)
        = -(Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by ring
    _ = 2 * Complex.I *
          ((Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by
        calc
          -(Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I))
              = (Complex.I * Complex.I) * (Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
                rw [Complex.I_mul_I]; ring
          _ = 2 * Complex.I *
                ((Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
                    Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by ring
    _ = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by rw [← hsin]

private theorem sum_e_Ioc_formula (θ : ℝ) (M N : ℕ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ n ∈ Finset.Ioc M (M + N), e (θ * (n : ℝ)) =
      (e (θ * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e (θ * ((M : ℝ) + 1 / 2))) /
        (2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ)) := by
  have hden := e_half_sub_neg_half θ
  have hden_nz : e (θ / 2) - e (-(θ / 2)) ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin)
  have hmul_tele :
      (e (θ / 2) - e (-(θ / 2))) * ∑ n ∈ Finset.Ioc M (M + N), e (θ * (n : ℝ)) =
        e (θ * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e (θ * ((M : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
    have hstep : ∀ n : ℕ,
        (e (θ / 2) - e (-(θ / 2))) * e (θ * (n : ℝ)) =
          e (θ * ((n : ℝ) + 1 / 2)) - e (θ * ((n : ℝ) - 1 / 2)) := by
      intro n
      rw [sub_mul, ← e_add, ← e_add,
        show θ / 2 + θ * (n : ℝ) = θ * ((n : ℝ) + 1 / 2) by ring,
        show -(θ / 2) + θ * (n : ℝ) = θ * ((n : ℝ) - 1 / 2) by ring]
    simp_rw [hstep]
    induction N with
    | zero => simp
    | succ K ih =>
      have hIoc : Finset.Ioc M (M + (K + 1)) = insert (M + K + 1) (Finset.Ioc M (M + K)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      push_cast; ring_nf
  rw [← hden, eq_div_iff hden_nz, mul_comm, hmul_tele]

/-- A bound for the cosecant quadratic form gives a two-sided dual large-sieve
estimate with a different error weight at every sample. -/
theorem dual_large_sieve_of_cosecant {κ : Type*} [DecidableEq κ] (J : Finset κ) (α ρ : κ → ℝ)
    (hsin : ∀r∈J,∀s∈J,r≠s → Real.sin (Real.pi*(α r-α s))≠0)
    (hperiod : ∀u : κ→ℂ, ‖∑r∈J,∑s∈J,if r=s then 0 else
      u r*star (u s)/((Real.sin (Real.pi*(α r-α s)):ℝ):ℂ)‖≤∑r∈J,ρ r*‖u r‖^2)
    (b : κ→ℂ) (M N : ℕ) :
    |(∑n∈Finset.Ioc M (M+N),‖∑r∈J,b r*e (α r*(n:ℝ))‖^2)-(N:ℝ)*∑r∈J,‖b r‖^2|≤
      ∑r∈J,ρ r*‖b r‖^2 := by
  let S := Finset.Ioc M (M+N)
  let c : κ→ℕ→ℂ := fun r n => e (α r*(n:ℝ))
  have hnorm_sq : ∀ n : ℕ, ((‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ J, ∑ s ∈ J, b r * star (b s) * e ((α r - α s) * (n : ℝ)) := by
    intro n
    let w := ∑ r ∈ J, b r * c r n
    have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hw]
    dsimp [w]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [c]
    simp only [map_mul, ← Complex.star_def, ← e_neg]
    rw [mul_mul_mul_comm, ← e_add]
    have harg : α r * (n : ℝ) + -(α s * (n : ℝ)) = (α r - α s) * (n : ℝ) := by ring
    rw [harg]
  have hsum_eq :
      ((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) =
        ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r ∈ J, ∑ s ∈ J,
            (if r = s then (0 : ℂ) else
              b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r ∈ J, ∑ n ∈ S, ∑ s ∈ J, b r * star (b s) * e ((α r - α s) * (n : ℝ))) =
        ∑ r ∈ J, ∑ s ∈ J, b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have hsplit : ∀ r s : κ,
        b r * star (b s) * (∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
          (if r = s then ((N : ℂ) * ((‖b r‖ ^ 2 : ℝ) : ℂ)) else 0) +
            (if r = s then 0 else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte, sub_self, zero_mul, e_zero, Finset.sum_const, S, Nat.card_Ioc,
          add_tsub_cancel_left, nsmul_eq_mul, add_zero]
        have hbb : b r * star (b r) = ((‖b r‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hbb]
        ring
      · simp [hrs]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hsplit r s]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hdiag : (∑ r ∈ J, ∑ s ∈ J, if r = s then (N : ℂ) * ((‖b r‖ ^ 2 : ℝ) : ℂ) else 0) =
        ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [Ne.symm hsr]
      · intro hn; exact absurd hr hn
    exact hdiag
  have hdiag_real :
      ((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) -
          ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ J, ∑ s ∈ J,
          (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
    rw [hsum_eq]; ring
  let u1 : κ → ℂ := fun r => b r * e (α r * ((M : ℝ) + 1 / 2))
  let u2 : κ → ℂ := fun r => b r * e (α r * ((M : ℝ) + (N : ℝ) + 1 / 2))
  have hu1_norm : ∀ r, ‖u1 r‖ = ‖b r‖ := fun r => by
    dsimp [u1]; rw [norm_mul, norm_e, mul_one]
  have hu2_norm : ∀ r, ‖u2 r‖ = ‖b r‖ := fun r => by
    dsimp [u2]; rw [norm_mul, norm_e, mul_one]
  have hsin_tele : ∀ r s : κ, r ∈ J → s ∈ J → r ≠ s →
      b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) =
        (1 / (2 * Complex.I)) *
          (u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ) -
           u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) := by
    intro r s hr hs hrs
    have hsin_nz := hsin r hr s hs hrs
    have hsum_formula : ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) =
        (e ((α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e ((α r - α s) * ((M : ℝ) + 1 / 2))) /
          (2 * Complex.I * ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) :=
      sum_e_Ioc_formula (α r - α s) M N hsin_nz
    have hu1_prod : u1 r * star (u1 s) = b r * star (b s) * e ((α r - α s) * ((M : ℝ) + 1 / 2)) := by
      dsimp [u1]
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add,
        show α r * ((M : ℝ) + 1 / 2) + -(α s * ((M : ℝ) + 1 / 2)) =
          (α r - α s) * ((M : ℝ) + 1 / 2) by ring]
    have hu2_prod : u2 r * star (u2 s) = b r * star (b s) * e ((α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2)) := by
      dsimp [u2]
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add,
        show α r * ((M : ℝ) + (N : ℝ) + 1 / 2) + -(α s * ((M : ℝ) + (N : ℝ) + 1 / 2)) =
          (α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2) by ring]
    rw [hsum_formula, hu1_prod, hu2_prod]
    have hsinC : ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_nz
    field_simp [Complex.I_ne_zero, hsinC]
  have hsplit_u :
      ∑ r ∈ J, ∑ s ∈ J,
        (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
      (1 / (2 * Complex.I)) *
        ((∑ r ∈ J, ∑ s ∈ J,
            if r = s then (0 : ℂ) else
              u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
         (∑ r ∈ J, ∑ s ∈ J,
            if r = s then (0 : ℂ) else
              u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))) := by
    have h1 :
        ∑ r ∈ J, ∑ s ∈ J,
          (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
        ∑ r ∈ J, ∑ s ∈ J,
          ((1 / (2 * Complex.I)) *
            ((if r = s then (0 : ℂ) else
                u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
             (if r = s then (0 : ℂ) else
                u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)))) := by
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      by_cases hrs : r = s
      · simp [hrs]
      · simp only [hrs, ↓reduceIte]
        exact hsin_tele r s hr hs hrs
    rw [h1]
    trans (1 / (2 * Complex.I)) * ∑ r ∈ J, ∑ s ∈ J,
      ((if r = s then (0 : ℂ) else
          u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
       (if r = s then (0 : ℂ) else
          u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    · congr 1
      simp_rw [Finset.sum_sub_distrib]
  have hdiff_norm :
      |∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 - (N : ℝ) * ∑ r ∈ J, ‖b r‖ ^ 2| ≤
        ∑ r ∈ J, ρ r * ‖b r‖^2 := by
    have hsub_eq := hdiag_real.trans hsplit_u
    have hnorm_lhs :
        |∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 - (N : ℝ) * ∑ r ∈ J, ‖b r‖ ^ 2| =
          ‖((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) -
            ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_lhs, hsub_eq, norm_mul]
    have hcoef : ‖(1 : ℂ) / (2 * Complex.I)‖ = 1 / 2 := by
      rw [one_div, norm_inv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
        one_div]
    have hb1 := hperiod u1
    have hb2 := hperiod u2
    simp_rw [hu1_norm] at hb1
    simp_rw [hu2_norm] at hb2
    rw [hcoef]
    have htri := norm_sub_le
      (∑ r ∈ J, ∑ s ∈ J,
        if r = s then (0 : ℂ) else u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))
      (∑ r ∈ J, ∑ s ∈ J,
        if r = s then (0 : ℂ) else u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))
    nlinarith
  exact hdiff_norm

/-- **Analytic Large Sieve Inequality (additive `N + δ⁻¹` form, valid for all `M, N : ℕ`)**:
for any finite `δ`-well-spaced family `α : κ → ℝ` mod `1` (`0 < δ ≤ 1`),
`∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem analytic_large_sieve_add_inv {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (a : ℕ → ℂ) (M N : ℕ) :
    ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let S := Finset.Ioc M (M + N)
  let c : κ → ℕ → ℂ := fun r n => e (α r * (n : ℝ))
  have hdual : ∀ b : κ → ℂ,
      ∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ ((N : ℝ) + δ⁻¹) * ∑ r ∈ J, ‖b r‖ ^ 2 := by
    intro b
    have hs (r : κ) (hr : r∈J) (s : κ) (hs : s∈J) (hrs : r≠s) :
        Real.sin (Real.pi*(α r-α s))≠0 := by
      intro h0
      obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h0
      have heq : α r-α s=(k:ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have H := (hws.2.2 r hr s hs hrs).trans (distToInt_le_abs_sub (α r-α s) k)
      rw [heq,sub_self,abs_zero] at H
      exact hws.1.not_ge H
    have H := dual_large_sieve_of_cosecant J α (fun _ => δ⁻¹) hs
      (fun u => by rw [←Finset.mul_sum]; exact hilbert_inequality_sin_pi J α hws u) b M N
    rw [←Finset.mul_sum] at H
    change |(∑n∈S,‖∑r∈J,b r*c r n‖^2)-(N:ℝ)*∑r∈J,‖b r‖^2|≤_ at H
    linarith [(abs_le.mp H).2]
  exact (duality_iff S J c (add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hws.1.le))).mpr hdual a

/-- **Sharp Analytic Large Sieve Inequality** (Montgomery–Vaughan):
for `1 ≤ N` and any finite `δ`-well-spaced family `α : κ → ℝ` mod `1` (`0 < δ ≤ 1`),
`∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤ (N - 1 + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem analytic_large_sieve {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (a : ℕ → ℂ) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let L : ℝ := ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2
  let E : ℝ := ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK_bd : ∀ K : ℕ, 1 ≤ K →
      L ≤ ((N : ℝ) - 1 + δ⁻¹ + (K : ℝ)⁻¹) * E := by
    intro K hK
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    let JK := J ×ˢ Finset.range K
    let β : κ × ℕ → ℝ := fun rk => (α rk.1 + (rk.2 : ℝ)) / (K : ℝ)
    have hws_K : WellSpacedModOne JK β (δ / K) := by
      refine ⟨div_pos hws.1 hK_pos, ?_, ?_⟩
      · have : (K : ℝ) ≥ 1 := by exact_mod_cast hK
        rw [div_le_one hK_pos]
        exact hws.2.1.trans this
      · rintro ⟨r1, k1⟩ h1 ⟨r2, k2⟩ h2 hne
        rw [Finset.mem_product, Finset.mem_range] at h1 h2
        let m : ℤ := round (β (r1, k1) - β (r2, k2))
        let t : ℝ := (β (r1, k1) - β (r2, k2)) - (m : ℝ)
        have ht_eq : distToInt (β (r1, k1) - β (r2, k2)) = |t| := rfl
        have hscale : (K : ℝ) * t =
            (α r1 - α r2) + ((k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ) : ℤ) := by
          dsimp [t, β]
          push_cast
          field_simp [hK_pos.ne']
          ring
        have hKt_ge : δ ≤ (K : ℝ) * |t| := by
          by_cases hr : r1 = r2
          · subst hr
            have hk_ne : k1 ≠ k2 := fun h => hne (by ext <;> simp [h])
            have hsub : (K : ℝ) * t = (((k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ) : ℤ) : ℝ) := by
              rw [hscale, sub_self, zero_add]
            have hz_ne : (k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ) ≠ 0 := by
              intro hz
              have hdvd : (K : ℤ) ∣ (k1 : ℤ) - (k2 : ℤ) := ⟨m, by linarith⟩
              have hlt1 : (k1 : ℤ) - (k2 : ℤ) < (K : ℤ) := by omega
              have hlt2 : -(K : ℤ) < (k1 : ℤ) - (k2 : ℤ) := by omega
              have h0 : (k1 : ℤ) - (k2 : ℤ) = 0 := by
                rcases hdvd with ⟨q, hq⟩
                have hq0 : q = 0 := by nlinarith
                rw [hq0, mul_zero] at hq
                exact hq
              omega
            have hz_ge1 : (1 : ℝ) ≤ |(((k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ) : ℤ) : ℝ)| := by
              have hz_abs : (1 : ℤ) ≤ |(k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ)| := by
                rcases lt_or_gt_of_ne hz_ne with hlt | hgt
                · rw [abs_of_neg hlt]; omega
                · rw [abs_of_pos hgt]; omega
              exact_mod_cast hz_abs
            rw [← abs_of_pos hK_pos, ← abs_mul, hsub]
            exact hws.2.1.trans hz_ge1
          · have hsp := hws.2.2 r1 h1.1 r2 h2.1 hr
            have hle := distToInt_le_abs_sub (α r1 - α r2) (-((k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ)))
            have heq : (α r1 - α r2) - ((-((k1 : ℤ) - (k2 : ℤ) - m * (K : ℤ)) : ℤ) : ℝ) =
                (K : ℝ) * t := by
              rw [hscale]
              push_cast
              ring
            rw [heq, abs_mul, abs_of_pos hK_pos] at hle
            exact hsp.trans hle
        rw [ht_eq]
        exact (div_le_iff₀' hK_pos).mpr hKt_ge
    let M' : ℕ := M * K + K - 1
    let N' : ℕ := (N - 1) * K + 1
    let b : ℕ → ℂ := fun m => if m % K = 0 then a (m / K) else 0
    have hK_nat_pos : 0 < K := by omega
    have hMN' : M' + N' = M * K + N * K := by
      dsimp [M', N']
      have hMK : 1 ≤ M * K + K := Nat.le_trans hK (Nat.le_add_left K (M * K))
      zify [hMK, hN]
      ring
    have htrig_K : ∀ rk : κ × ℕ, trigPoly b M' N' (β rk) = trigPoly a M N (α rk.1) := by
      intro ⟨r, k⟩
      dsimp [trigPoly, β]
      rw [hMN']
      have hsum_zero : ∑ m ∈ (Finset.Ioc M' (M * K + N * K)).filter (fun m => m % K ≠ 0),
          b m * e ((α r + k) / K * m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne := (Finset.mem_filter.mp hm).2
        simp [b, hne]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc M' (M * K + N * K)) (fun m => m % K = 0),
        hsum_zero, add_zero]
      refine Finset.sum_bij (fun m _ => m / K) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Ioc] at hm
        obtain ⟨⟨hm1, hm2⟩, hmod⟩ := hm
        have hdvd : K ∣ m := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_right q hK_nat_pos]
        rw [Finset.mem_Ioc]
        dsimp [M'] at hm1
        constructor
        · by_contra hle
          have hqM : q ≤ M := by omega
          have : K * q ≤ M * K + K - 1 := by
            have : K * q ≤ M * K := by nlinarith
            omega
          omega
        · nlinarith
      · intro m1 hm1 m2 hm2 heq
        have h1 : K ∣ m1 := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hm1).2
        have h2 : K ∣ m2 := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hm2).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        refine ⟨n * K, ?_, Nat.mul_div_left n hK_nat_pos⟩
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left n K⟩
        · dsimp [M']
          have hn1 : M + 1 ≤ n := hn.1
          have : (M + 1) * K ≤ n * K := Nat.mul_le_mul_right K hn1
          have : M * K + K ≤ n * K := by linarith
          omega
        · nlinarith [hn.2]
      · intro m hm
        have hmod : m % K = 0 := (Finset.mem_filter.mp hm).2
        have hdvd : K ∣ m := Nat.dvd_of_mod_eq_zero hmod
        dsimp [b]
        simp only [hmod, ↓reduceIte]
        congr 1
        let q := m / K
        have hq : m = q * K := (Nat.div_mul_cancel hdvd).symm
        have hmdiv : (m : ℝ) / (K : ℝ) = (q : ℝ) := by
          conv_lhs => rw [hq]
          rw [Nat.cast_mul]
          field_simp [hK_pos.ne']
        have harg : (α r + (k : ℝ)) / (K : ℝ) * (m : ℝ) =
            α r * (q : ℝ) + (((k * q : ℕ) : ℤ) : ℝ) := by
          calc
            (α r + (k : ℝ)) / (K : ℝ) * (m : ℝ)
                = (α r + (k : ℝ)) * ((m : ℝ) / (K : ℝ)) := by ring
            _ = (α r + (k : ℝ)) * (q : ℝ) := by rw [hmdiv]
            _ = α r * (q : ℝ) + (((k * q : ℕ) : ℤ) : ℝ) := by
                rw [Int.cast_natCast, Nat.cast_mul]; ring
        rw [harg, e_add_int]
    have hE_K : ∑ m ∈ Finset.Ioc M' (M' + N'), ‖b m‖ ^ 2 = E := by
      rw [hMN']
      have hsum_zero : ∑ m ∈ (Finset.Ioc M' (M * K + N * K)).filter (fun m => m % K ≠ 0),
          ‖b m‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne := (Finset.mem_filter.mp hm).2
        simp [b, hne]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc M' (M * K + N * K)) (fun m => m % K = 0),
        hsum_zero, add_zero]
      refine Finset.sum_bij (fun m _ => m / K) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Ioc] at hm
        obtain ⟨⟨hm1, hm2⟩, hmod⟩ := hm
        have hdvd : K ∣ m := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_right q hK_nat_pos, Finset.mem_Ioc]
        dsimp [M'] at hm1
        constructor
        · by_contra hle; have hqM : q ≤ M := by omega
          have : K * q ≤ M * K := by nlinarith
          omega
        · nlinarith
      · intro m1 hm1 m2 hm2 heq
        have h1 : K ∣ m1 := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hm1).2
        have h2 : K ∣ m2 := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hm2).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        refine ⟨n * K, ?_, Nat.mul_div_left n hK_nat_pos⟩
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left n K⟩
        · dsimp [M']
          have : (M + 1) * K ≤ n * K := Nat.mul_le_mul_right K hn.1
          have : M * K + K ≤ n * K := by linarith
          omega
        · nlinarith [hn.2]
      · intro m hm
        simp [b, (Finset.mem_filter.mp hm).2]
    have hls := analytic_large_sieve_add_inv JK β hws_K b M' N'
    simp_rw [htrig_K] at hls
    rw [hE_K] at hls
    have hLHS : ∑ rk ∈ JK, ‖trigPoly a M N (α rk.1)‖ ^ 2 = (K : ℝ) * L := by
      dsimp [JK, L]
      rw [Finset.sum_product]
      have hconst : ∀ r ∈ J, ∑ _k ∈ Finset.range K, ‖trigPoly a M N (α r)‖ ^ 2 =
          (K : ℝ) * ‖trigPoly a M N (α r)‖ ^ 2 := fun r _ => by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    have hRHS : ((N' : ℝ) + (δ / (K : ℝ))⁻¹) = (K : ℝ) * ((N : ℝ) - 1 + δ⁻¹ + (K : ℝ)⁻¹) := by
      dsimp [N']
      have h1 : 1 ≤ N := hN
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
      field_simp [hK_pos.ne']
      ring
    rw [hLHS, hRHS, mul_assoc] at hls
    exact le_of_mul_le_mul_left hls hK_pos
  have hlim : Filter.Tendsto (fun K : ℕ => ((N : ℝ) - 1 + δ⁻¹ + (K : ℝ)⁻¹) * E)
      Filter.atTop (𝓝 (((N : ℝ) - 1 + δ⁻¹) * E)) := by
    have hinv : Filter.Tendsto (fun K : ℕ => (K : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds.add hinv).mul_const E)
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hK_bd⟩)

/-- Analytic Large Sieve in `(N + π δ⁻¹)` form, valid for all `M, N : ℕ`. -/
theorem analytic_large_sieve_le_add_pi_inv {κ : Type*} (J : Finset κ) (α : κ → ℝ) {δ : ℝ}
    (hws : WellSpacedModOne J α δ) (a : ℕ → ℂ) (M N : ℕ) :
    ∑ r ∈ J, ‖trigPoly a M N (α r)‖ ^ 2 ≤
      ((N : ℝ) + Real.pi * δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have h1 := analytic_large_sieve_add_inv J α hws a M N
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hden : 0 ≤ δ⁻¹ := (inv_pos.mpr hws.1).le
  have hE : 0 ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : (N : ℝ) + δ⁻¹ ≤ (N : ℝ) + Real.pi * δ⁻¹ := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hle hE)

/-! ### Farey-Point Spacing and Rényi's Prime-Modulus Variance -/

/-- Set of reduced Farey pairs `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a < q`, and `Nat.Coprime a q`. -/
def fareyPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q).biUnion fun q =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

/-- Rational point `(a / q : ℝ)` associated with a Farey pair `(q, a)`. -/
def fareyFraction (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / (p.1 : ℝ)

/-- The denominators of two distinct reduced Farey fractions give their individual
spacing before passing to a common lower bound. -/
theorem farey_pair_spacing {Q : ℕ} {p1 p2 : ℕ×ℕ} (hp1 : p1∈fareyPairs Q)
    (hp2 : p2∈fareyPairs Q) (hne : p1≠p2) :
    ((p1.1:ℝ)*(p2.1:ℝ))⁻¹ ≤ distToInt (fareyFraction p1-fareyFraction p2) := by
  rw [fareyPairs, Finset.mem_biUnion] at hp1 hp2
  rcases hp1 with ⟨q1, hq1_mem, hp1'⟩
  rcases hp2 with ⟨q2, hq2_mem, hp2'⟩
  rw [Finset.mem_image] at hp1' hp2'
  rcases hp1' with ⟨a1, ha1_mem, rfl⟩
  rcases hp2' with ⟨a2, ha2_mem, rfl⟩
  rw [Finset.mem_Icc] at hq1_mem hq2_mem
  rw [Finset.mem_filter, Finset.mem_range] at ha1_mem ha2_mem
  let m : ℤ := round (fareyFraction (q1, a1) - fareyFraction (q2, a2))
  let num : ℤ := (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) - m * (q1 : ℤ) * (q2 : ℤ)
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hq1_dvd : (q1 : ℤ) ∣ (a1 : ℤ) * (q2 : ℤ) :=
      ⟨(a2 : ℤ) + m * (q2 : ℤ), by dsimp [num] at h0; linarith⟩
    have hq2_dvd : (q2 : ℤ) ∣ (a2 : ℤ) * (q1 : ℤ) :=
      ⟨(a1 : ℤ) - m * (q1 : ℤ), by dsimp [num] at h0; linarith⟩
    have hc1 : IsCoprime (q1 : ℤ) (a1 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ha1_mem.2.symm
    have hc2 : IsCoprime (q2 : ℤ) (a2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ha2_mem.2.symm
    have hd1Z : (q1 : ℤ) ∣ (q2 : ℤ) := hc1.dvd_of_dvd_mul_left hq1_dvd
    have hd2Z : (q2 : ℤ) ∣ (q1 : ℤ) := hc2.dvd_of_dvd_mul_left hq2_dvd
    have hd1 : q1 ∣ q2 := Int.natCast_dvd_natCast.mp hd1Z
    have hd2 : q2 ∣ q1 := Int.natCast_dvd_natCast.mp hd2Z
    have hq_eq : q1 = q2 := Nat.dvd_antisymm hd1 hd2
    subst hq_eq
    have hm_eq : (a1 : ℤ) - (a2 : ℤ) = m * (q1 : ℤ) := by
      have hq1_ne : (q1 : ℤ) ≠ 0 := by omega
      have hmul : ((a1 : ℤ) - (a2 : ℤ) - m * (q1 : ℤ)) * (q1 : ℤ) = 0 := by
        dsimp [num] at h0; linarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact absurd h hq1_ne
    have hm0 : m = 0 := by
      have hq1_Z : (0 : ℤ) < q1 := by exact_mod_cast hq1_mem.1
      have ha1 : (a1 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha1_mem.1
      have ha2 : (a2 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha2_mem.1
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have : m ≤ -1 := by omega
        have : m * (q1 : ℤ) ≤ -(q1 : ℤ) := by nlinarith
        omega
      · have : 1 ≤ m := by omega
        have : (q1 : ℤ) ≤ m * (q1 : ℤ) := by nlinarith
        omega
    rw [hm0, zero_mul] at hm_eq
    have ha_eq : a1 = a2 := by omega
    exact hne (by simp [ha_eq])
  have hnum_ge1 : (1 : ℝ) ≤ |(num : ℝ)| := by
    have hnat : 1 ≤ num.natAbs := by omega
    have hreal : (1 : ℝ) ≤ (num.natAbs : ℝ) := by exact_mod_cast hnat
    simpa [Int.cast_abs] using hreal
  have hq1_pos : (0 : ℝ) < q1 := by exact_mod_cast hq1_mem.1
  have hq2_pos : (0 : ℝ) < q2 := by exact_mod_cast hq2_mem.1
  have hden_pos : (0 : ℝ) < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1_pos hq2_pos
  have hdiff_eq : fareyFraction (q1, a1) - fareyFraction (q2, a2) - (m : ℝ) =
      (num : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
    dsimp [fareyFraction, num]
    push_cast
    field_simp [hq1_pos.ne', hq2_pos.ne']
  change ((q1:ℝ)*(q2:ℝ))⁻¹ ≤ |fareyFraction (q1,a1)-fareyFraction (q2,a2)-(m:ℝ)|
  rw [hdiff_eq,abs_div,abs_of_pos hden_pos,←one_div]
  exact div_le_div_of_nonneg_right hnum_ge1 hden_pos.le

/-- The denominator of a Farey pair lies in the specified order range. -/
theorem farey_denominator_mem {Q : ℕ} {p : ℕ×ℕ} (hp : p∈fareyPairs Q) : p.1∈Finset.Icc 1 Q := by
  obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
  exact hq

/-- Reduced Farey fractions up to denominator Q are uniformly separated modulo one. -/
theorem wellSpacedModOne_fareyPairs {Q : ℕ} (hQ : 1 ≤ Q) :
    WellSpacedModOne (fareyPairs Q) fareyFraction ((Q : ℝ) ^ 2)⁻¹ := by
  have h : (1:ℝ)≤Q := by exact_mod_cast hQ
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ h),?_⟩
  intro p hp q hq hpq
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_Icc.mp (farey_denominator_mem hp)
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (farey_denominator_mem hq)
  apply le_trans _ (farey_pair_spacing hp hq hpq)
  apply inv_anti₀ (by positivity)
  rw [sq];gcongr <;> exact_mod_cast ‹_›

/-- **Farey Large Sieve Inequality**:
for `1 ≤ Q` and `1 ≤ N`, summing `‖trigPoly a M N (a / q)‖ ^ 2` over reduced Farey pairs `(q, a)`
is bounded by `(N - 1 + Q ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem farey_large_sieve (a : ℕ → ℂ) (M : ℕ) {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hls := analytic_large_sieve (fareyPairs Q) fareyFraction (wellSpacedModOne_fareyPairs hQ) a M hN
  rw [inv_inv] at hls
  refine hls.trans_eq' ?_
  dsimp [fareyPairs, fareyFraction]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_image]
    · intro r1 _ r2 _ h; exact (Prod.mk.inj h).2
  · intro q1 _ q2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨q, r⟩ h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, h1'⟩
    rcases h2 with ⟨_, _, h2'⟩
    exact hne (by exact (Prod.mk.inj (h1'.trans h2'.symm)).1)

/-- Farey Large Sieve for all `M, N : ℕ` (including `N = 0` or `Q = 0`). -/
theorem farey_large_sieve_add_sq (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp [trigPoly]
    exact mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hls := analytic_large_sieve_add_inv (fareyPairs Q) fareyFraction
    (wellSpacedModOne_fareyPairs hQ) a M N
  rw [inv_inv] at hls
  refine hls.trans_eq' ?_
  dsimp [fareyPairs, fareyFraction]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_image]
    · intro r1 _ r2 _ h; exact (Prod.mk.inj h).2
  · intro q1 _ q2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨q, r⟩ h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, h1'⟩
    rcases h2 with ⟨_, _, h2'⟩
    exact hne (by exact (Prod.mk.inj (h1'.trans h2'.symm)).1)

/-- Residue-class sum `∑_{n ∈ Ioc M (M + N), n ≡ h [MOD q]} a n`. -/
def residueSum (a : ℕ → ℂ) (M N q h : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD q]), a n

private theorem parseval_mod_prime (p : ℕ) (hp_pos : 0 < p) (b : ℕ → ℂ) :
    ((p : ℝ) * ∑ h ∈ Finset.range p, ‖b h‖ ^ 2 : ℝ) =
      ∑ r ∈ Finset.range p, ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hc :
      ((p : ℂ) * ∑ h ∈ Finset.range p, ((‖b h‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ Finset.range p,
          ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ r : ℕ,
        ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
            b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      intro r
      let w := ∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))
      have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hw]
      dsimp [w]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add]
      have harg : (r : ℝ) * (h1 : ℝ) / (p : ℝ) + -((r : ℝ) * (h2 : ℝ) / (p : ℝ)) =
          (r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ) := by push_cast; ring
      rw [harg]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ h1 ∈ Finset.range p, ∑ r ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))) =
        ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h2 _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have hgeo : ∀ h1 h2 : ℕ, h1 ∈ Finset.range p → h2 ∈ Finset.range p →
        ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) =
          if h1 = h2 then (p : ℂ) else 0 := by
      intro h1 h2 hh1 hh2
      rw [Finset.mem_range] at hh1 hh2
      by_cases heq : h1 = h2
      · subst heq
        simp [e_zero]
      · simp only [heq, ↓reduceIte]
        let z := e (((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))
        have hz_pow : ∀ r : ℕ, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) = z ^ r := by
          intro r
          dsimp [z, e]
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hzp : z ^ p = 1 := by
          rw [← hz_pow p]
          have harg : (p : ℝ) * (((h1 : ℤ) : ℝ) - ((h2 : ℤ) : ℝ)) / (p : ℝ) =
              0 + (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) := by
            have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
            push_cast
            field_simp [hpR]
            ring
          rw [harg, e_add_int, e_zero]
        have hz_ne : z ≠ 1 := by
          intro h1z
          dsimp [z, e] at h1z
          rw [Complex.exp_eq_one_iff] at h1z
          obtain ⟨k, hk⟩ := h1z
          have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
          have hdiv : ((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
            have hmul : (((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
                (k : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast at hk ⊢; linear_combination hk
            exact mul_right_cancel₀ hden hmul
          have hre' := congrArg Complex.re hdiv
          simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre'
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
          have hZ : (h1 : ℤ) - (h2 : ℤ) = k * (p : ℤ) := by
            have hmulR : (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
              field_simp [hpR] at hre'
              push_cast at hre' ⊢
              linarith [hre']
            exact_mod_cast hmulR
          have h1Z : (h1 : ℤ) < (p : ℤ) := by exact_mod_cast hh1
          have h2Z : (h2 : ℤ) < (p : ℤ) := by exact_mod_cast hh2
          have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
          rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
          · have : k ≤ -1 := by omega
            have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
            omega
          · simp at hZ; omega
          · have : 1 ≤ k := by omega
            have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
            omega
        simp_rw [hz_pow]
        have hsum_gp := geom_sum_mul z p
        rw [hzp, sub_self, mul_eq_zero] at hsum_gp
        exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1 hh1 => ?_
    rw [Finset.sum_eq_single h1]
    · rw [hgeo h1 h1 hh1 hh1]
      simp only [ite_true]
      have hbb : b h1 * star (b h1) = ((‖b h1‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hbb]
      ring
    · intro h2 hh2 hne
      rw [hgeo h1 h2 hh1 hh2]
      simp [hne.symm]
    · intro hnot
      exact absurd hh1 hnot
  exact_mod_cast hc

private theorem sum_e_div_prime_eq_zero {p r : ℕ} (hp_pos : 0 < p) (hr_pos : 0 < r) (hr_lt : r < p) :
    ∑ h ∈ Finset.range p, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
  let z := e ((r : ℝ) / (p : ℝ))
  have hz_pow : ∀ h : ℕ, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = z ^ h := fun h => by
    dsimp [z, e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzp : z ^ p = 1 := by
    rw [← hz_pow p]
    have harg : (r : ℝ) * (p : ℝ) / (p : ℝ) = 0 + ((r : ℤ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      push_cast; field_simp [hpR]; ring
    rw [harg, e_add_int, e_zero]
  have hz_ne : z ≠ 1 := by
    intro h1z
    dsimp [z, e] at h1z
    rw [Complex.exp_eq_one_iff] at h1z
    obtain ⟨k, hk⟩ := h1z
    have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiv : ((r : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
      have hmul : (((r : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast at hk ⊢; linear_combination hk
      exact mul_right_cancel₀ hden hmul
    have hre := congrArg Complex.re hdiv
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hrZ : (r : ℤ) = k * (p : ℤ) := by
      have hmulR : ((r : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hpR] at hre; linarith [hre]
      exact_mod_cast hmulR
    have hr_posZ : (0 : ℤ) < r := by exact_mod_cast hr_pos
    have hr_ltZ : (r : ℤ) < p := by exact_mod_cast hr_lt
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp_pos
    rcases le_or_gt k 0 with hk0 | hk1
    · have : k * (p : ℤ) ≤ 0 := by nlinarith
      omega
    · have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
      omega
  simp_rw [hz_pow]
  have hsum_gp := geom_sum_mul z p
  rw [hzp, sub_self, mul_eq_zero] at hsum_gp
  exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)

/-- **Rényi's Prime-Modulus Variance Bound** via the Large Sieve:
for `1 ≤ N` and `1 ≤ Q`, setting `Z = ∑_{n ∈ Ioc M (M + N)} a n`,
`∑_{p ≤ Q prime} p * ∑_{h < p} ‖residueSum a M N p h - Z / p‖ ^ 2 ≤ (N - 1 + Q ^ 2) * ∑_{n} ‖a n‖ ^ 2`. -/
theorem renyi_prime_variance_large_sieve (a : ℕ → ℂ) (M : ℕ) {N Q : ℕ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime,
        (p : ℝ) * ∑ h ∈ Finset.range p,
          ‖residueSum a M N p h - (∑ n ∈ Finset.Ioc M (M + N), a n) / (p : ℂ)‖ ^ 2 ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let Z : ℂ := ∑ n ∈ Finset.Ioc M (M + N), a n
  have hp_identity : ∀ p : ℕ, p.Prime →
      ((p : ℝ) * ∑ h ∈ Finset.range p, ‖residueSum a M N p h - Z / (p : ℂ)‖ ^ 2) =
        ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖trigPoly a M N ((r : ℝ) / (p : ℝ))‖ ^ 2 := by
    intro p hp
    have hp_pos : 0 < p := hp.pos
    let b : ℕ → ℂ := fun h => residueSum a M N p h - Z / (p : ℂ)
    have hsum_b : ∑ h ∈ Finset.range p, b h = 0 := by
      have hZ : ∑ h ∈ Finset.range p, residueSum a M N p h = Z := by
        dsimp [residueSum, Z]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext n
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨h, _, hn, _⟩; exact hn
          · intro hn
            exact ⟨n % p, Nat.mod_lt n hp_pos, hn, (Nat.mod_modEq n p).symm⟩
        · intro h1 hh1 h2 hh2 hne
          rw [Function.onFun, Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_filter] at hn1 hn2
          have hm1 : n % p = h1 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh1)) ▸ hn1.2
          have hm2 : n % p = h2 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh2)) ▸ hn2.2
          exact hne (hm1.symm.trans hm2)
      simp_rw [b, Finset.sum_sub_distrib, hZ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      field_simp [hpC]
      ring
    rw [parseval_mod_prime p hp_pos b]
    have hsplit_r : Finset.range p =
        insert 0 ((Finset.range p).filter (fun r => Nat.Coprime r p)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hr
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · left; rfl
        · right
          refine ⟨hr, ?_⟩
          exact ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hr0 hr)).symm
      · rintro (rfl | ⟨hr, _⟩)
        · exact hp_pos
        · exact hr
    have hsum_split :
        ∑ r ∈ Finset.range p, ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 =
          ‖∑ h ∈ Finset.range p, b h * e ((0 : ℕ) * (h : ℝ) / (p : ℝ))‖ ^ 2 +
            ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
              ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 := by
      calc
        ∑ r ∈ Finset.range p, ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2
            = ∑ r ∈ insert 0 ((Finset.range p).filter (fun r => Nat.Coprime r p)),
                ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 :=
              Finset.sum_congr hsplit_r fun _ _ => rfl
        _ = ‖∑ h ∈ Finset.range p, b h * e ((0 : ℕ) * (h : ℝ) / (p : ℝ))‖ ^ 2 +
              ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
                ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 :=
              Finset.sum_insert (by simp [hp.ne_one])
    rw [hsum_split]
    have hzero : ∑ h ∈ Finset.range p, b h * e ((0 : ℕ) * (h : ℝ) / (p : ℝ)) = 0 := by
      simpa [e_zero] using hsum_b
    rw [hzero, norm_zero, sq, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hcop : Nat.Coprime r p := (Finset.mem_filter.mp hr).2
    have hnot0 : r ≠ 0 := by
      intro hr0; subst hr0; rw [Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop
    have hr_lt : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have horth : ∑ h ∈ Finset.range p, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 :=
      sum_e_div_prime_eq_zero hp_pos (Nat.pos_of_ne_zero hnot0) hr_lt
    have htrig : ∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ)) =
        trigPoly a M N ((r : ℝ) / (p : ℝ)) := by
      have hsub_z : ∑ h ∈ Finset.range p, (Z / (p : ℂ)) * e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
        rw [← Finset.mul_sum, horth, mul_zero]
      have hsub_split :
          ∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ)) =
            (∑ h ∈ Finset.range p, residueSum a M N p h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))) -
              ∑ h ∈ Finset.range p, (Z / (p : ℂ)) * e ((r : ℝ) * (h : ℝ) / (p : ℝ)) := by
        simp only [b, sub_mul, Finset.sum_sub_distrib]
      rw [hsub_split, hsub_z, sub_zero]
      dsimp [residueSum, trigPoly]
      have hin : ∀ h ∈ Finset.range p,
          (∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD p]), a n) *
            e ((r : ℝ) * (h : ℝ) / (p : ℝ)) =
          ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD p]),
            a n * e ((r : ℝ) / (p : ℝ) * (n : ℝ)) := by
        intro h hh
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hmod := (Finset.mem_filter.mp hn).2
        have hnp : n % p = h := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh)) ▸ hmod
        let q := n / p
        have hn_eq : n = p * q + h := by
          change n = p * (n / p) + h
          rw [← hnp, Nat.div_add_mod]
        have harg : (r : ℝ) / (p : ℝ) * (n : ℝ) =
            (r : ℝ) * (h : ℝ) / (p : ℝ) + (((r * q : ℕ) : ℤ) : ℝ) := by
          conv_lhs => rw [hn_eq]
          rw [Nat.cast_add, Nat.cast_mul, Int.cast_natCast, Nat.cast_mul]
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
          field_simp [hpR]
          ring
        rw [harg, e_add_int]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_biUnion]
      · congr 1
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨h, _, hn, _⟩; exact hn
        · intro hn
          exact ⟨n % p, Nat.mod_lt n hp_pos, hn, (Nat.mod_modEq n p).symm⟩
      · intro h1 hh1 h2 hh2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_filter] at hn1 hn2
        have hm1 : n % p = h1 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh1)) ▸ hn1.2
        have hm2 : n % p = h2 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh2)) ▸ hn2.2
        exact hne (hm1.symm.trans hm2)
    rw [htrig]
  calc
    ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime,
        (p : ℝ) * ∑ h ∈ Finset.range p, ‖residueSum a M N p h - Z / (p : ℂ)‖ ^ 2
        = ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime,
            ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
              ‖trigPoly a M N ((r : ℝ) / (p : ℝ))‖ ^ 2 :=
          Finset.sum_congr rfl fun p hp => hp_identity p (Finset.mem_filter.mp hp).2
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro q _ _
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
        farey_large_sieve a M hN hQ

end HilbertAndAnalyticLargeSieve
end AnalyticNumberTheory.SieveMethods
end
#print axioms AnalyticNumberTheory.SieveMethods.renyi_prime_variance_large_sieve
