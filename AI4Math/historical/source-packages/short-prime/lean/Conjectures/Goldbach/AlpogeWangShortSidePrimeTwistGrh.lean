import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity


section

open scoped BigOperators Classical

namespace BlueShortPrimeTwist
noncomputable section

def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)

theorem phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖=1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]

theorem remove_mask_cost {q v lo hi : ℕ} [NeZero q] (hv : v≠0)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ p ∈ (Finset.Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
        χ (p : ZMod q)*phase t p‖ ≤
      ‖∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, χ (p : ZMod q)*phase t p‖+
        (v.primeFactors.card : ℝ) := by
  let S := (Finset.Icc lo hi).filter Nat.Prime
  let f (p : ℕ) := χ (p : ZMod q)*phase t p
  let B := S.filter (fun p => ¬p.Coprime v)
  have hB : B ⊆ v.primeFactors := by
    intro p hp
    obtain ⟨hpS,hcop⟩ := Finset.mem_filter.mp hp
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpS).2
    exact hpPrime.mem_primeFactors (by
      by_contra hnd
      exact hcop (hpPrime.coprime_iff_not_dvd.mpr hnd)) hv
  have hNorm (p : ℕ) : ‖f p‖≤1 := by
    dsimp only [f]
    rw [norm_mul,phase_norm,mul_one]
    exact χ.norm_le_one _
  have hBound : ‖∑ p ∈ B, f p‖ ≤ (v.primeFactors.card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ B, ‖f p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ B, (1:ℝ) := Finset.sum_le_sum (fun p _ => hNorm p)
      _ = (B.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast Finset.card_le_card hB
  have hs := Finset.sum_filter_add_sum_filter_not (s:=S) (p:=fun p => p.Coprime v) f
  have he : (∑ p ∈ S.filter (fun p => p.Coprime v), f p) =
      (∑ p ∈ S, f p)-(∑ p ∈ B, f p) := eq_sub_of_add_eq hs
  simp only [← Finset.filter_filter]
  change ‖∑ p ∈ S.filter (fun p => p.Coprime v), f p‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hBound)

end
end BlueShortPrimeTwist

end

section

/- Shifted zero sum for the unit-step Perron kernel. Window and harmonic
   summation are adapted from the verified GoldbachDensity
   reciprocal_zero_sum_of_windows proof, SHA-256
   cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4.
   The bin index measures distance to the translated ordinate, not to zero. -/

open Complex GoldbachDensityProgression
open scoped BigOperators Classical

namespace BlueShortPrimeTwist
noncomputable section

def shiftedOrdinate (t : ℝ) (s : ℂ) : ℂ := s-(t : ℂ)*I

@[simp] theorem shiftedOrdinate_re (t : ℝ) (s : ℂ) :
    (shiftedOrdinate t s).re=s.re := by simp [shiftedOrdinate,Complex.mul_re,Complex.mul_im]

@[simp] theorem shiftedOrdinate_im (t : ℝ) (s : ℂ) :
    (shiftedOrdinate t s).im=s.im-t := by simp [shiftedOrdinate,Complex.mul_re,Complex.mul_im]

theorem shifted_reciprocal_zero_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t T : ℝ) (hT : 2≤T)
    (ht : |t|≤T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2)
    (hZ : ∀ z ∈ Z, 0<z.re ∧ z.re<1 ∧ |z.im-t|≤T ∧ χ.LFunction z=0) :
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)/‖shiftedOrdinate t z‖) ≤
        (120 / Real.log (23/22)) * (Real.log (4*(q : ℝ)*T))^2 := by
  let A : ℝ := 10 / Real.log (23/22)
  let L := Real.log (4*(q : ℝ)*T)
  let w (z : ℂ) : ℝ := analyticOrderNatAt χ.LFunction z
  let level (z : ℂ) := ⌊|z.im-t|⌋₊
  let J := ⌊T⌋₊+1
  let shell (j : ℕ) := Z.filter (fun z => level z=j)
  have hA : 0≤A := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hq : (1 : ℝ)≤q := by exact_mod_cast (show 1≤q from q.pos_of_neZero)
  have hLhalf : 1/2≤L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show 2≤4*(q : ℝ)*T by nlinarith)
    dsimp only [L]
    linarith only [h,Real.log_two_gt_d9]
  have hjT {j : ℕ} (hj : j<J) : (j : ℝ)≤T :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le (by linarith))
  have hmaps (z : ℂ) (hz : z∈Z) : level z∈Finset.range J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hZ z hz).2.2.1))
  have hloc {j : ℕ} {z : ℂ} (hz : z∈shell j) :
      z∈Z ∧ (j:ℝ)≤|z.im-t| ∧ |z.im-t|<(j:ℝ)+1 := by
    obtain ⟨hzZ,hj⟩ := Finset.mem_filter.mp hz
    rw [←hj]
    exact ⟨hzZ,Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have hcount (j : ℕ) (hj : j<J) : (∑ z ∈ shell j, w z)≤2*A*L := by
    have hw (S : Finset ℂ) (c : ℝ) (hc : |c-t|=(j:ℝ))
        (hS : ∀ z∈S,z∈Z ∧ |z.im-c|≤1) : (∑ z ∈ S,w z)≤A*L := by
      have hAbsC : |c|≤2*T := by
        have hc' : |c|≤|c-t|+|t| := by simpa using abs_add_le (c-t) t
        linarith [hc,hjT hj]
      have hlog : Real.log ((q : ℝ)*(2+|c|))≤L := by
        apply Real.log_le_log (by positivity)
        calc
          _ ≤ (q : ℝ)*(4*T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      have hWin := primitive_character_window_count χ hprim c S hGRH
        (fun z hz => let h := hZ z (hS z hz).1
          ⟨h.1,h.2.1,h.2.2.2,(hS z hz).2⟩)
      exact hWin.trans (mul_le_mul_of_nonneg_left hlog hA)
    have hp : (∑ z ∈ (shell j).filter (fun z => 0≤z.im-t),w z)≤A*L := by
      apply hw _ (t+(j:ℝ)) (by rw [show t+(j:ℝ)-t=(j:ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg _)])
      intro z hz
      obtain ⟨hs,him⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzZ,hlo,hhi⟩ := hloc hs
      rw [abs_of_nonneg him] at hlo hhi
      exact ⟨hzZ,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have hn : (∑ z ∈ (shell j).filter (fun z => ¬0≤z.im-t),w z)≤A*L := by
      apply hw _ (t-(j:ℝ)) (by rw [show t-(j:ℝ)-t=-(j:ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)])
      intro z hz
      obtain ⟨hs,him⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzZ,hlo,hhi⟩ := hloc hs
      rw [abs_of_neg (lt_of_not_ge him)] at hlo hhi
      exact ⟨hzZ,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    rw [←Finset.sum_filter_add_sum_filter_not (shell j) (fun z => 0≤z.im-t) w]
    linarith only [hp,hn]
  have hbin (j : ℕ) (hj : j<J) :
      (∑ z ∈ shell j, w z/‖shiftedOrdinate t z‖)≤(4*A*L)*((j:ℝ)+1)⁻¹ := by
    have hi (z : ℂ) (hz : z∈shell j) : ‖shiftedOrdinate t z‖⁻¹≤2/((j:ℝ)+1) := by
      obtain ⟨hzZ,hlo,_⟩ := hloc hz
      obtain ⟨hz0,hz1,_,hroot⟩ := hZ z hzZ
      have hre := Complex.abs_re_le_norm (shiftedOrdinate t z)
      rw [shiftedOrdinate_re,hGRH z hz0 hz1 hroot] at hre
      norm_num at hre
      have hnorm : 0<‖shiftedOrdinate t z‖ := by linarith
      rw [←one_div,div_le_div_iff₀ hnorm (by positivity : 0<(j:ℝ)+1)]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · norm_num
        linarith
      · have hj1 : (1:ℝ)≤j := by exact_mod_cast hj'
        have him := Complex.abs_im_le_norm (shiftedOrdinate t z)
        rw [shiftedOrdinate_im] at him
        linarith only [hj1,hlo,him]
    calc
      _ ≤ ∑ z ∈ shell j, w z*(2/((j:ℝ)+1)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hi z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ shell j,w z)*(2/((j:ℝ)+1)) := (Finset.sum_mul ..).symm
      _ ≤ (2*A*L)*(2/((j:ℝ)+1)) := mul_le_mul_of_nonneg_right (hcount j hj) (by positivity)
      _ = _ := by ring
  have hJ : (J:ℝ)≤4*(q:ℝ)*T := by
    have hF := Nat.floor_le (show 0≤T by linarith)
    dsimp only [J]
    rw [Nat.cast_add_one]
    nlinarith
  have hHarm : (harmonic J : ℝ)≤3*L := by
    have hJ0 : (0:ℝ)<J := by dsimp [J]; positivity
    have hLog : Real.log (J:ℝ)≤L := Real.log_le_log hJ0 hJ
    linarith only [harmonic_le_one_add_log J,hLog,hLhalf]
  calc
    _ = ∑ j ∈ Finset.range J, ∑ z ∈ shell j, w z/‖shiftedOrdinate t z‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => w z/‖shiftedOrdinate t z‖)).symm
    _ ≤ ∑ j ∈ Finset.range J,(4*A*L)*((j:ℝ)+1)⁻¹ :=
      Finset.sum_le_sum fun j hj => hbin j (Finset.mem_range.mp hj)
    _ = (4*A*L)*(harmonic J:ℝ) := by rw [←Finset.mul_sum]; simp [harmonic]
    _ ≤ (4*A*L)*(3*L) := mul_le_mul_of_nonneg_left hHarm (by positivity)
    _ = _ := by dsimp only [A,L]; ring


end
end BlueShortPrimeTwist

end

section

open Complex Set GoldbachDensity GoldbachDensityProgression
open scoped BigOperators Classical

namespace BlueShortPrimeTwist
noncomputable section

def shiftedKernel (x t : ℝ) (z : ℂ) : ℂ :=
  unitPerronKernel x (shiftedOrdinate t z)

theorem shiftedKernel_analytic {x : ℝ} (hx : 0<x) (t : ℝ) {z : ℂ} (hz : 0<z.re) :
    AnalyticAt ℂ (shiftedKernel x t) z := by
  have ha : AnalyticAt ℂ (shiftedOrdinate t) z := by
    unfold shiftedOrdinate
    fun_prop
  exact (unitPerronKernel_analyticAt hx (by simpa using hz :
    0<(shiftedOrdinate t z).re)).comp ha

theorem shiftedKernel_zero_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t T x : ℝ)
    (hx : 0<x) (hT : 2≤T) (ht : |t|≤T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2)
    (hZ : ∀ z ∈ Z, 0<z.re ∧ z.re<1 ∧ |z.im-t|≤T ∧ χ.LFunction z=0) :
    ‖∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℂ)*shiftedKernel x t z‖ ≤
      Real.sqrt (x+1)*((120/Real.log (23/22))*(Real.log (4*(q:ℝ)*T))^2) := by
  calc
    _ ≤ ∑ z ∈ Z, ‖(analyticOrderNatAt χ.LFunction z : ℂ)*shiftedKernel x t z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, Real.sqrt (x+1) *
        ((analyticOrderNatAt χ.LFunction z : ℝ)/‖shiftedOrdinate t z‖) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hz0,hz1,_,hzL⟩ := hZ z hz
      have hn := unitPerronKernel_norm (s:=shiftedOrdinate t z) hx (by simpa using hz0.le)
      rw [shiftedOrdinate_re,hGRH z hz0 hz1 hzL,←Real.sqrt_eq_rpow] at hn
      rw [norm_mul,Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_reciprocal_zero_sum χ hprim t T hT ht Z hGRH hZ)
      (Real.sqrt_nonneg _)

theorem shifted_rectangle_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hnp : χ≠1)
    {a b u v t T x : ℝ} (hx : 0<x) (ha : 0<a) (hal : a<1/2) (hb : 1<b)
    (hu : u<0) (hv : 0<v) (hT : 2≤T) (ht : |t|≤T)
    (hL : -T≤u-t) (hU : v-t≤T)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2)
    (hsafe : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.im≠u ∧ z.im≠v) :
    ‖rectangleBoundary a b u v (fun z => -logDeriv χ.LFunction z * shiftedKernel x t z) /
      (2*Real.pi*I)‖ ≤ Real.sqrt (x+1)*((120/Real.log (23/22))*(Real.log (4*(q:ℝ)*T))^2) := by
  obtain ⟨Z,hZ,hRect⟩ := character_weighted_rectangle_of_GRH χ (shiftedKernel x t)
    (fun s hs => shiftedKernel_analytic hx t hs) ha hal hb hu hv hGRH hsafe
  have hπ : (2*Real.pi*I : ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [hRect,mul_div_cancel_left₀ _ hπ,if_neg hnp,zero_sub,norm_neg]
  refine shiftedKernel_zero_sum χ hprim t T x hx hT ht Z hGRH (fun z hz => ?_)
  obtain ⟨hz0,hz1,hlo,hhi,hzL⟩ := (hZ z).mp hz
  exact ⟨hz0,hz1,abs_le.mpr ⟨by linarith,by linarith⟩,hzL⟩


end
end BlueShortPrimeTwist

end

section

/- Twisting the coefficients by n^(-it) is the same as shifting the
   Dirichlet series vertically. The smoothing inversion is the verified
   GoldbachDensityProgression.smoothed_lseries_perron. -/

open Complex MeasureTheory Filter Set ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression
open scoped BigOperators Classical Interval

namespace BlueShortPrimeTwist
noncomputable section

def baseCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q)*(vonMangoldt n : ℂ)

def twistedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  baseCoeff χ n*phase t n

@[simp] theorem baseCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    baseCoeff χ 0=0 := by simp [baseCoeff]

@[simp] theorem twistedCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    twistedCoeff χ t 0=0 := by simp [twistedCoeff]

theorem phase_eq_cpow (t : ℝ) {n : ℕ} (hn : n≠0) :
    phase t n=(n : ℂ)^(-(t : ℂ)*I) := by
  have hnc : (n : ℂ)≠0 := by exact_mod_cast hn
  unfold phase
  rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  push_cast
  congr 1
  ring

theorem twistedCoeff_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1<s.re) : LSeriesSummable (twistedCoeff χ t) s := by
  have hbase : Summable (LSeries.term (baseCoeff χ) s) :=
    LSeriesSummable_twist_vonMangoldt χ hs
  apply Summable.of_norm
  convert hbase.norm using 1
  funext n
  simp only [LSeries.norm_term_eq,twistedCoeff,norm_mul,phase_norm,mul_one]

theorem twistedCoeff_LSeries_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) :
    LSeries (twistedCoeff χ t) s = LSeries (baseCoeff χ) (s+(t:ℂ)*I) := by
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  have hnc : (n : ℂ)≠0 := by exact_mod_cast hn
  rw [LSeries.term_def₀ (twistedCoeff_zero χ t),LSeries.term_def₀ (baseCoeff_zero χ),
    twistedCoeff,phase_eq_cpow t hn,neg_add,Complex.cpow_add _ _ hnc]
  rw [←neg_mul]
  ring

theorem baseCoeff_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (baseCoeff χ) s = -logDeriv χ.LFunction s := by
  have he := LSeries_twist_vonMangoldt_eq χ hs
  rw [← deriv_LFunction_eq_deriv_LSeries χ hs, ← LFunction_eq_LSeries χ hs] at he
  change LSeries (baseCoeff χ) s = -deriv χ.LFunction s / χ.LFunction s at he
  simpa only [logDeriv_apply,neg_div] using he

theorem twistedCoeff_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1<s.re) :
    LSeries (twistedCoeff χ t) s = -logDeriv χ.LFunction (s+(t:ℂ)*I) := by
  rw [twistedCoeff_LSeries_eq]
  apply baseCoeff_logDeriv χ
  simpa [Complex.add_re,Complex.mul_re] using hs

def weightedTriangle (a : ℕ → ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (X+1), a n*((X:ℂ)-n)

theorem weightedTriangle_difference (a : ℕ → ℂ) (X : ℕ) :
    weightedTriangle a (X+1)-weightedTriangle a X =
      ∑ n ∈ Finset.range (X+1), a n := by
  unfold weightedTriangle
  rw [Finset.sum_range_succ]
  simp only [sub_self,mul_zero,add_zero,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring

/-- Multiplying by the cutoff turns the accepted normalized weight into
the unnormalized triangular sum, for any summable coefficient sequence. -/
theorem weightedTriangle_mellinInv (a : ℕ → ℂ) (ha₀ : a 0=0) (ha : LSeriesSummable a 2)
    {X : ℕ} (hX : 0<X) :
    weightedTriangle a X = (X : ℂ)*mellinInv 2
      (fun s => LSeries a s*(1/(s*(s+1)))) (1/(X:ℝ)) := by
  have hXR : (0:ℝ)<X := by exact_mod_cast hX
  have hXC : (X:ℂ)≠0 := by exact_mod_cast hX.ne'
  rw [smoothed_lseries_perron a ha₀ ha (one_div_pos.mpr hXR)]
  rw [tsum_eq_sum (s:=Finset.range (X+1)) (fun n hn => ?_)]
  · rw [weightedTriangle,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hn0 : n=0
    · simp [hn0,ha₀]
    have hnR : (0:ℝ)<n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have hnX : (n:ℝ)≤X := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    have hI : (n:ℝ)*(1/(X:ℝ))∈Set.Ioc (0:ℝ) 1 := by
      rw [mul_one_div]
      exact ⟨div_pos hnR hXR,(div_le_one hXR).mpr hnX⟩
    rw [perronWeight, Set.indicator_of_mem hI]
    push_cast
    field_simp
  · have hnX : X<n := by
      by_contra! h
      exact hn (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    have hnR : (X:ℝ)<n := by exact_mod_cast hnX
    have hI : (n:ℝ)*(1/(X:ℝ))∉Set.Ioc (0:ℝ) 1 := by
      intro h
      rw [mul_one_div] at h
      exact (not_le_of_gt hnR) ((div_le_one hXR).mp h.2)
    rw [perronWeight,Set.indicator_of_notMem hI,mul_zero]

set_option maxHeartbeats 800000 in
theorem translated_triangular_inversion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {X : ℕ} (hX : 0<X) :
    weightedTriangle (twistedCoeff χ t) X =
      (X : ℂ)*mellinInv 2 (fun s =>
        -logDeriv χ.LFunction (s+(t:ℂ)*I)*(1/(s*(s+1)))) (1/(X:ℝ)) := by
  rw [weightedTriangle_mellinInv _ (twistedCoeff_zero χ t)
    (twistedCoeff_summable χ t (by norm_num)) hX]
  apply congrArg (fun v : ℂ => (X:ℂ)*v)
  unfold mellinInv
  apply congrArg (fun v : ℂ => (1/(2*Real.pi) : ℝ) • v)
  apply integral_congr_ae
  filter_upwards with y
  have hs : 1 < (((2 : ℝ) : ℂ)+(y : ℂ)*I).re := by norm_num
  rw [twistedCoeff_logDeriv χ t hs]


end
end BlueShortPrimeTwist

end

section

/- Algebra of the translated Perron integral and integrability on its
   right-hand line. There is no t-dependent loss on this line. -/

open Complex MeasureTheory Filter Set ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression
open scoped BigOperators Classical Interval

namespace BlueShortPrimeTwist
noncomputable section

def rightLine (y : ℝ) : ℂ := (2:ℂ)+(y:ℂ)*I

@[simp] theorem rightLine_re (y : ℝ) : (rightLine y).re=2 := by
  simp [rightLine,Complex.mul_re]

@[simp] theorem rightLine_im (y : ℝ) : (rightLine y).im=y := by
  simp [rightLine,Complex.mul_im]

theorem rightLine_add (t y : ℝ) :
    rightLine y+(t:ℂ)*I = rightLine (y+t) := by unfold rightLine; push_cast; ring

theorem rightLine_shift (t y : ℝ) :
    shiftedOrdinate t (rightLine y)=rightLine (y-t) := by
  unfold shiftedOrdinate rightLine
  push_cast
  ring

def triangleKernel (x : ℝ) (s : ℂ) : ℂ := (x:ℂ)^(s+1)/(s*(s+1))

theorem unit_eq_triangle_difference (x : ℝ) (s : ℂ) :
    unitPerronKernel x s = triangleKernel (x+1) s-triangleKernel x s := by
  simp only [unitPerronKernel,triangleKernel,Complex.ofReal_add,Complex.ofReal_one,sub_div]

def seriesCap : ℝ := rightLineBound

theorem seriesCap_nonneg : 0 ≤ seriesCap := rightLineBound_nonneg

theorem logDeriv_right_cap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y : ℝ) : ‖-logDeriv χ.LFunction (rightLine y)‖ ≤ seriesCap := by
  simpa only [seriesCap,negLogL,logDeriv_apply,neg_div] using
    negLogL_bound_right χ (rightLine_re y)

theorem right_denominator_lower (y : ℝ) :
    1+y^2 ≤ ‖rightLine y‖*‖rightLine y+1‖ := by
  have h1 : ‖rightLine y‖^2=4+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, rightLine_re,rightLine_im]
    ring
  have hr : (rightLine y+1).re=3 := by norm_num [Complex.add_re]
  have hi : (rightLine y+1).im=y := by simp [Complex.add_im]
  have h2 : ‖rightLine y+1‖^2=9+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
    ring
  have hle : ‖rightLine y‖ ≤ ‖rightLine y+1‖ := by nlinarith [norm_nonneg (rightLine y+1)]
  nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (rightLine y))]

theorem triangle_right_bound {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖triangleKernel x (rightLine y)‖ ≤ x^3/(1+y^2) := by
  rw [triangleKernel,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re,rightLine_re,Complex.one_re,show (2+1:ℝ)=3 by norm_num, show x^(3:ℝ)=x^(3:ℕ) from Real.rpow_natCast x 3]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (right_denominator_lower y)

set_option maxHeartbeats 4000000 in
theorem triangle_product_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hnp : χ≠1) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => -logDeriv χ.LFunction (rightLine (y+t)) *
      triangleKernel x (rightLine y)) := by
  have hLine : Continuous rightLine := by unfold rightLine; fun_prop
  have hTranslate : Continuous (fun a : ℝ => a+t) := continuous_id.add continuous_const
  have hContinuous : Continuous (fun y : ℝ => -logDeriv χ.LFunction (rightLine (y+t))) := by
    have hh := (negLogL_continuous_right χ).comp hTranslate
    simpa only [Function.comp_def,negLogL,logDeriv_apply,neg_div,verticalPoint,rightLine,
      Complex.ofReal_ofNat] using hh
  have hKernel : Continuous (fun y : ℝ => triangleKernel x (rightLine y)) := by
    have hAdd : Continuous (fun y : ℝ => rightLine y+1) := hLine.add continuous_const
    unfold triangleKernel
    refine Continuous.div
      ((continuous_const_cpow' (a:=(x:ℂ)) (Complex.ofReal_ne_zero.mpr hx.ne')).comp hAdd)
      (hLine.mul hAdd) (fun y => ?_)
    exact mul_ne_zero (by intro he; have h := congrArg Complex.re he; simp at h)
      (by intro he; have h := congrArg Complex.re he; norm_num [Complex.add_re] at h)
  have hM : Integrable (fun y : ℝ => (seriesCap*x^3)*(1+y^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (seriesCap*x^3)
  refine hM.mono' (hContinuous.mul hKernel).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  calc
    _ ≤ seriesCap*(x^3/(1+y^2)) :=
      mul_le_mul (logDeriv_right_cap χ (y+t)) (triangle_right_bound hx y)
        (norm_nonneg _) seriesCap_nonneg
    _ = _ := by ring

theorem triangle_as_right_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 0 < X) :
    weightedTriangle (twistedCoeff χ t) X = (1/(2*Real.pi):ℝ) •
      (∫ y : ℝ, -logDeriv χ.LFunction (rightLine (y+t))*
        triangleKernel (X:ℝ) (rightLine y)) := by
  have hXR : (0:ℝ) < X := by exact_mod_cast hX
  have hXC : (X:ℂ)≠0 := by exact_mod_cast hX.ne'
  rw [translated_triangular_inversion χ t hX]
  unfold mellinInv
  rw [mul_smul_comm,← integral_const_mul]
  apply congrArg (fun v : ℂ => (1/(2*Real.pi):ℝ) • v)
  apply integral_congr_ae
  filter_upwards with y
  change (X:ℂ)*((((1/(X:ℝ):ℝ):ℂ)^(-rightLine y))*
      (-logDeriv χ.LFunction (rightLine y+(t:ℂ)*I)*
        (1/(rightLine y*(rightLine y+1))))) =
      -logDeriv χ.LFunction (rightLine (y+t))*triangleKernel (X:ℝ) (rightLine y)
  rw [rightLine_add,triangleKernel,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hXR.ne'),
    Complex.cpow_one,Complex.ofReal_div,Complex.ofReal_one,one_div,
    Complex.inv_cpow_ofReal_nonneg hXR.le,Complex.cpow_neg,inv_inv,Complex.ofReal_natCast]
  ring

theorem sharp_as_right_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hnp : χ≠1) (t : ℝ) {X : ℕ} (hX : 0 < X) :
    (∑ n ∈ Finset.range (X+1), twistedCoeff χ t n) =
      (1/(2*Real.pi):ℝ) • (∫ y : ℝ,
        -logDeriv χ.LFunction (rightLine y)*shiftedKernel (X:ℝ) t (rightLine y)) := by
  have hXR : (0:ℝ) < X := by exact_mod_cast hX
  have hXI : (0:ℝ) < X+1 := by linarith
  let F (y : ℝ) :=
    -logDeriv χ.LFunction (rightLine y)*shiftedKernel (X:ℝ) t (rightLine y)
  rw [←weightedTriangle_difference,triangle_as_right_integral χ t (by omega),
    triangle_as_right_integral χ t hX,←smul_sub]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← integral_sub (triangle_product_integrable χ hnp t hXI)
      (triangle_product_integrable χ hnp t hXR)]
  apply congrArg (fun v : ℂ => (1/(2*Real.pi):ℝ) • v)
  have hShift :
      (∫ y : ℝ, F (y+t))=∫ y : ℝ, F y := integral_add_right_eq_self F t
  change _ = ∫ y : ℝ, F y
  rw [←hShift]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,shiftedKernel,rightLine_shift,add_sub_cancel_right,
    Nat.cast_add,Nat.cast_one,unit_eq_triangle_difference]
  ring

end
end BlueShortPrimeTwist

end

section

open Complex MeasureTheory Set Filter
open scoped BigOperators Classical Interval

namespace BlueShortPrimeTwist
noncomputable section

def invOneAbs (y : ℝ) : ℝ := (1+|y|)⁻¹

private theorem invOneAbs_continuous : Continuous invOneAbs := by
  unfold invOneAbs
  exact (continuous_const.add continuous_abs).inv₀ (fun y => (show 0 < 1+|y| by positivity).ne')

theorem integral_invOneAbs_centered {R : ℝ} (hR : 0 ≤ R) :
    (∫ y : ℝ in -R..R, invOneAbs y)=2*Real.log (1+R) := by
  have hpos : (∫ y : ℝ in 0..R, invOneAbs y)=Real.log (1+R) := by
    calc
      _ = ∫ y : ℝ in 0..R, (y+1)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hy0 : 0≤y := by rw [uIcc_of_le hR] at hy; exact hy.1
        rw [invOneAbs,abs_of_nonneg hy0,add_comm]
      _ = ∫ y : ℝ in (0:ℝ)+1..R+1, y⁻¹ := intervalIntegral.integral_comp_add_right _ 1
      _ = _ := by
        rw [zero_add,integral_inv_of_pos (by norm_num) (by linarith),div_one,add_comm]
  have hneg : (∫ y : ℝ in -R..0, invOneAbs y)=(∫ y : ℝ in 0..R, invOneAbs y) := by
    have h := intervalIntegral.integral_comp_neg (f:=invOneAbs) (a:=0) (b:=R)
    simpa only [invOneAbs,abs_neg,neg_zero] using h.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (invOneAbs_continuous.intervalIntegrable (-R) 0)
    (invOneAbs_continuous.intervalIntegrable 0 R),hneg,hpos]
  ring

theorem integral_invOneAbs_shifted {u v t R : ℝ} (hR : 0≤R) (huv : u≤v)
    (hu : -R≤u-t) (hv : v-t≤R) :
    (∫ y : ℝ in u..v, invOneAbs (y-t))≤2*Real.log (1+R) := by
  rw [intervalIntegral.integral_comp_sub_right]
  calc
    _ ≤ ∫ y : ℝ in -R..R, invOneAbs y :=
      intervalIntegral.integral_mono_interval hu (sub_le_sub_right huv t) hv
        (Eventually.of_forall (fun y => by unfold invOneAbs; positivity))
        (invOneAbs_continuous.intervalIntegrable _ _)
    _ = _ := integral_invOneAbs_centered hR

theorem left_inverse_bound (y : ℝ) :
    (‖((1/4:ℝ):ℂ)+(y:ℂ)*I‖)⁻¹ ≤ 5*invOneAbs y := by
  let z : ℂ := ((1/4:ℝ):ℂ)+(y:ℂ)*I
  have hr : z.re=1/4 := by simp [z,Complex.mul_re]
  have hi : z.im=y := by simp [z,Complex.mul_im]
  have H1 := Complex.abs_re_le_norm z
  have H2 := Complex.abs_im_le_norm z
  rw [hr,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))] at H1
  rw [hi] at H2
  have hz : 0<‖z‖ := by linarith
  change ‖z‖⁻¹ ≤ 5*invOneAbs y
  rw [invOneAbs,←one_div,←div_eq_mul_inv,div_le_div_iff₀ hz (by positivity)]
  nlinarith

def reciprocalSquare (y : ℝ) : ℝ := |y|^(-2:ℝ)

theorem reciprocalSquare_Ioi_integrable {R : ℝ} (hR : 0 < R) :
    IntegrableOn reciprocalSquare (Set.Ioi R) := by
  refine (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hR).congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp [reciprocalSquare,abs_of_pos (hR.trans hy)]

theorem reciprocalSquare_Iic_integrable {R : ℝ} (hR : 0 < R) :
    IntegrableOn reciprocalSquare (Set.Iic (-R)) := by
  rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding (fun y : ℝ => -y) := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def,reciprocalSquare,abs_neg,neg_preimage,neg_Iic,neg_neg]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact reciprocalSquare_Ioi_integrable hR

theorem integral_reciprocalSquare_Ioi {R : ℝ} (hR : 0 < R) :
    (∫ y in Set.Ioi R, reciprocalSquare y)=1/R := by
  calc
    _ = ∫ y : ℝ in Set.Ioi R, y^(-2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp [reciprocalSquare,abs_of_pos (hR.trans hy)]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hR]
      norm_num [Real.rpow_neg_one,one_div]

theorem integral_reciprocalSquare_tails {R : ℝ} (hR : 0 < R) :
    (∫ y in Set.Iic (-R)∪Set.Ioi R, reciprocalSquare y)=2/R := by
  have hI : (∫ y in Set.Iic (-R), reciprocalSquare y)=1/R := by
    rw [←integral_comp_neg_Ioi R reciprocalSquare]
    simp only [reciprocalSquare,abs_neg]
    exact integral_reciprocalSquare_Ioi hR
  rw [setIntegral_union (Iic_disjoint_Ioi (by linarith : -R≤R))
    measurableSet_Ioi (reciprocalSquare_Iic_integrable hR)
    (reciprocalSquare_Ioi_integrable hR),hI,integral_reciprocalSquare_Ioi hR]
  ring

theorem norm_tail_le_reciprocalSquare {F : ℝ → ℂ} (hF : Integrable F)
    {u v R C : ℝ} (hR : 0<R) (hu : u≤-R) (hv : R≤v) (hC : 0≤C)
    (hbound : ∀ y∈(Set.Ioc u v)ᶜ, ‖F y‖≤C*reciprocalSquare y) :
    ‖(∫ y : ℝ,F y)-(∫ y in u..v,F y)‖≤C*(2/R) := by
  have huv : u≤v := by linarith
  have hs : (Set.Ioc u v)ᶜ ⊆ Set.Iic (-R)∪Set.Ioi R := by
    intro y hy
    change ¬(u<y ∧ y≤v) at hy
    by_cases hyu : y≤u
    · exact Or.inl (hyu.trans hu)
    · exact Or.inr (hv.trans_lt (by by_contra! hn; exact hy ⟨lt_of_not_ge hyu,hn⟩))
  have hI : IntegrableOn (fun y => C*reciprocalSquare y) (Set.Iic (-R)∪Set.Ioi R) :=
    ((reciprocalSquare_Iic_integrable hR).union (reciprocalSquare_Ioi_integrable hR)).const_mul C
  rw [intervalIntegral.integral_of_le huv,←integral_add_compl measurableSet_Ioc hF,add_sub_cancel_left]
  calc
    _ ≤ ∫ y in (Set.Ioc u v)ᶜ, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Set.Ioc u v)ᶜ, C*reciprocalSquare y := by
      apply integral_mono_ae hF.norm.restrict (hI.mono_set hs)
      filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
      exact hbound y hy
    _ ≤ ∫ y in Set.Iic (-R)∪Set.Ioi R,C*reciprocalSquare y :=
      setIntegral_mono_set hI (Eventually.of_forall (fun _ => by unfold reciprocalSquare; positivity)) hs.eventuallySubset
    _ = _ := by rw [integral_const_mul,integral_reciprocalSquare_tails hR]


end
end BlueShortPrimeTwist

end

section

open Complex MeasureTheory Set Filter DirichletCharacter GoldbachDensity GoldbachDensityProgression
open scoped BigOperators Classical Interval

namespace BlueShortPrimeTwist
noncomputable section

def lineAt (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*I

@[simp] theorem lineAt_re (a y : ℝ) : (lineAt a y).re=a := by
  simp [lineAt,Complex.mul_re]

@[simp] theorem lineAt_im (a y : ℝ) : (lineAt a y).im=y := by
  simp [lineAt,Complex.mul_im]

theorem lineAt_shift (a y t : ℝ) :
    shiftedOrdinate t (lineAt a y) = lineAt a (y-t) := by
  unfold shiftedOrdinate lineAt
  push_cast
  ring

theorem shifted_kernel_horiz {x y t T a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hT : 0 < T)
    (hy : T/2 ≤ |y-t|) (hX : (x+1)^2 ≤ T) :
    ‖shiftedKernel x t (lineAt a y)‖ ≤ 2 := by
  rw [shiftedKernel,lineAt_shift]
  have h := unitPerronKernel_norm (s:=lineAt a (y-t)) hx (by simpa using ha)
  rw [lineAt_re] at h
  have hden := Complex.abs_im_le_norm (lineAt a (y-t))
  rw [lineAt_im] at hden
  have hD : 0 < ‖lineAt a (y-t)‖ := by linarith
  apply h.trans
  rw [div_le_iff₀ hD]
  have hp : (x+1)^a ≤ (x+1)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha2
  rw [Real.rpow_two] at hp
  linarith

theorem shifted_kernel_left {x : ℝ} (hx : 0 < x) (t y : ℝ) :
    ‖shiftedKernel x t (lineAt (1/4) y)‖ ≤ 5*Real.sqrt (x+1)*invOneAbs (y-t) := by
  rw [shiftedKernel,lineAt_shift]
  have h := unitPerronKernel_norm (s:=lineAt (1/4) (y-t)) hx (by simp)
  rw [lineAt_re,div_eq_mul_inv] at h
  have hp : (x+1)^((1:ℝ)/4) ≤ Real.sqrt (x+1) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact h.trans ((mul_le_mul hp (left_inverse_bound (y-t)) (by positivity)
    (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem shifted_kernel_right_tail {x t y : ℝ} (hx : 0 < x)
    (hy : 0 < |y|) (ht : |t| ≤ |y|/2) :
    ‖shiftedKernel x t (rightLine y)‖ ≤ 8*(x+1)^3*reciprocalSquare y := by
  rw [shiftedKernel,rightLine_shift,unit_eq_triangle_difference]
  have hxy : |y| ≤ |y-t|+|t| := by
    have h := abs_add_le (y-t) t
    rwa [sub_add_cancel] at h
  have hsq : |y|^2 ≤ 4*(1+(y-t)^2) := by
    have hm : |y|/2 ≤ |y-t| := by linarith
    have hm2 := mul_le_mul hm hm (by positivity) (abs_nonneg _)
    rw [←pow_two,←pow_two,sq_abs] at hm2
    nlinarith
  have hsmall : x^3 ≤ (x+1)^3 := by gcongr <;> linarith
  calc
    _ ≤ ‖triangleKernel (x+1) (rightLine (y-t))‖+
        ‖triangleKernel x (rightLine (y-t))‖ := norm_sub_le _ _
    _ ≤ (x+1)^3/(1+(y-t)^2)+x^3/(1+(y-t)^2) :=
      (add_le_add (triangle_right_bound (by linarith) _) (triangle_right_bound hx _))
    _ ≤ 2*(x+1)^3/(1+(y-t)^2) := by
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [reciprocalSquare,Real.rpow_neg (abs_nonneg _),Real.rpow_two,←div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (2*(x+1)^3)*|y|^2 ≤ (2*(x+1)^3)*(4*(1+(y-t)^2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring

end
end BlueShortPrimeTwist

end

section

open Complex MeasureTheory Set Filter DirichletCharacter GoldbachDensity GoldbachDensityProgression
open scoped BigOperators Classical Interval

namespace BlueShortPrimeTwist
noncomputable section

private theorem sharp_right_integrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hnp : χ ≠ 1) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y => -logDeriv χ.LFunction (rightLine y) * shiftedKernel x t (rightLine y)) := by
  let G (y : ℝ) := -logDeriv χ.LFunction (rightLine (y+t)) * triangleKernel (x+1) (rightLine y)
      - -logDeriv χ.LFunction (rightLine (y+t)) * triangleKernel x (rightLine y)
  have hG : Integrable G :=
    (triangle_product_integrable χ hnp t (show 0 < x+1 by linarith)).sub
      (triangle_product_integrable χ hnp t hx)
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable hG
  refine ht.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_def,G,shiftedKernel,rightLine_shift,unit_eq_triangle_difference,
    ←sub_eq_add_neg,sub_add_cancel,mul_sub]

def shortZeroConstant : ℝ := 120/Real.log (23/22)
def shortHorizontalConstant : ℝ := contourLogDerivBound*(4+3*(10/Real.log (23/22)))
def shortPrimitiveConstant : ℝ :=
  shortZeroConstant + 16*seriesCap + 10*contourLogDerivBound + 8*shortHorizontalConstant + 1

theorem shortPrimitiveConstant_pos : 0 < shortPrimitiveConstant := by
  have hl : 0 < Real.log (23/22) := Real.log_pos (by norm_num)
  unfold shortPrimitiveConstant shortZeroConstant shortHorizontalConstant
  positivity [seriesCap_nonneg,contourLogDerivBound_pos]

set_option maxHeartbeats 3000000 in
theorem primitive_sharp_shifted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hnp : χ ≠ 1)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2)
    {m : ℕ} (hm : 0 < m) {T t : ℝ} (hT : 2 ≤ T) (ht : |t| ≤ T/2)
    (hX : ((m:ℝ)+1)^4 ≤ T) :
    ‖∑ n ∈ Finset.range (m+1), twistedCoeff χ t n‖ ≤
      shortPrimitiveConstant * (Real.sqrt ((m:ℝ)+1)*(Real.log (16*(q:ℝ)*T))^2) := by
  obtain ⟨u,hu,v,hv,hsafe,horizontal,left⟩ := primitive_good_contour χ hp T hT hGRH
  let L := Real.log (16*(q:ℝ)*T)
  let x : ℝ := m
  let D := (10:ℝ)/Real.log (23/22)
  let Y := Real.log ((q:ℝ)*(2+(T+1)))
  let K := contourLogDerivBound
  let H := shortHorizontalConstant
  have hx : 0 < x := by dsimp only [x]; exact_mod_cast hm
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hL : 1 ≤ L := by
    have harg : (4:ℝ) ≤ 16*(q:ℝ)*T := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)]
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<4) harg
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hlog
    change 1 ≤ Real.log (16*(q:ℝ)*T)
    norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hlog,Real.log_two_gt_d9]
  have hY : 0 ≤ Y := Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)])
  have hYL : Y ≤ L := by
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ (q:ℝ)*(16*T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hD : 0 < D := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hK : 0 < K := contourLogDerivBound_pos
  have hH : 0 ≤ H := by
    change 0 ≤ K*(4+3*D)
    positivity
  have hpoly : K * (1+3*(D*Y+1))*Y ≤ H*L^2 := by
    have hsum : 1+3*(D*Y+1) ≤ (4+3*D)*L := by
      nlinarith only [hL,mul_le_mul_of_nonneg_left hYL hD.le]
    calc
      _ ≤ K*((4+3*D)*L)*L := mul_le_mul
        (mul_le_mul_of_nonneg_left hsum hK.le) hYL hY (by positivity)
      _ = _ := by change _ = (K*(4+3*D))*L^2; ring
  have hleftLog (y : ℝ) (hy : y ∈ Icc u v) :
      ‖-logDeriv χ.LFunction (lineAt (1/4) y)‖ ≤ K*L := by
    rw [norm_neg]
    apply (left _ (by simp) (by simpa using hy)).trans
    exact mul_le_mul_of_nonneg_left hYL hK.le
  have hhorLog (a y : ℝ) (ha : a ∈ Icc (1/4:ℝ) 2) (hy : y=u ∨ y=v) :
      ‖-logDeriv χ.LFunction (lineAt a y)‖ ≤ H*L^2 := by
    rw [norm_neg]
    apply (horizontal _ (by simpa using ha.1) (by simpa using ha.2) (by simpa using hy)).trans
    exact hpoly
  have hT0 : 0 < T := by linarith
  have ht₁ := (abs_le.mp ht).1
  have ht₂ := (abs_le.mp ht).2
  have hu0 : u < 0 := by linarith [hu.2]
  have hv0 : 0 < v := by linarith [hv.1]
  have huv : u ≤ v := hu0.le.trans hv0.le
  have hulo : -(3*T) ≤ u-t := by linarith [hu.1]
  have hvhi : v-t ≤ 3*T := by linarith [hv.2]
  let F (z : ℂ) := -logDeriv χ.LFunction z * shiftedKernel x t z
  have hX2 : (x+1)^2 ≤ T := calc
    _ ≤ (x+1)^4 := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := hX
  have hX3 : (x+1)^3 ≤ T := calc
    _ ≤ (x+1)^4 := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := hX
  have hHor (y : ℝ) (hy : y=u ∨ y=v) :
      ‖∫ a : ℝ in (1/4)..2, F (lineAt a y)‖ ≤ 4*H*L^2 := by
    have hyt : T/2 ≤ |y-t| := by
      rcases hy with he | he
      · rw [he]; linarith [hu.2,neg_abs_le (u-t)]
      · rw [he]; linarith [hv.1,le_abs_self (v-t)]
    have hbound (a : ℝ) (ha : a ∈ uIoc (1/4:ℝ) 2) :
        ‖F (lineAt a y)‖ ≤ (H*L^2)*2 := by
      rw [uIoc_of_le (by norm_num)] at ha
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul (hhorLog a y ⟨ha.1.le,ha.2⟩ hy)
        (shifted_kernel_horiz hx (by linarith [ha.1]) ha.2 hT0 hyt hX2)
        (norm_nonneg _) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
    norm_num
    nlinarith only [show 0 ≤ H*L^2 by positivity]
  have hLeft : ‖∫ y : ℝ in u..v, F (lineAt (1/4) y)‖ ≤ 10*K*Real.sqrt (x+1)*L^2 := by
    let M := (K*L)*(5*Real.sqrt (x+1))
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hc : Continuous (fun y : ℝ => M*invOneAbs (y-t)) := by
      unfold invOneAbs
      have ha : Continuous (fun y : ℝ => |y-t|) := (continuous_id.sub continuous_const).abs
      exact continuous_const.mul ((continuous_const.add ha).inv₀ (fun y => (show 0 < 1+|y-t| by positivity).ne'))
    have he := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) huv
      (f:=fun y => F (lineAt (1/4) y)) (g:=fun y => M*invOneAbs (y-t))
      (Eventually.of_forall (fun y hy => by
        dsimp only [F]
        rw [norm_mul]
        exact (mul_le_mul (hleftLog y ⟨hy.1.le,hy.2⟩)
          (shifted_kernel_left hx t y) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)))
      (hc.intervalIntegrable (μ:=volume) _ _)
    have hlog : Real.log (1+3*T) ≤ L := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)]
    calc
      _ ≤ ∫ y : ℝ in u..v,M*invOneAbs (y-t) := he
      _ ≤ M*(2*L) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((integral_invOneAbs_shifted (show 0 ≤ 3*T by positivity) huv hulo hvhi).trans (by linarith)) hM
      _ = _ := by dsimp only [M]; ring
  have hTail : ‖(∫ y : ℝ,F (rightLine y))-(∫ y in u..v,F (rightLine y))‖ ≤ 16*seriesCap := by
    let C := seriesCap*(8*(x+1)^3)
    have hC : 0 ≤ C := by dsimp only [C]; positivity [seriesCap_nonneg]
    have hdom (y : ℝ) (hy : y ∈ (Ioc u v)ᶜ) : ‖F (rightLine y)‖ ≤ C*reciprocalSquare y := by
      have hTy : T ≤ |y| := by
        change ¬(u<y ∧ y≤v) at hy
        by_cases hyu : y ≤ u
        · linarith [hu.2,neg_abs_le y]
        · have hyv : v < y := lt_of_not_ge (fun h => hy ⟨lt_of_not_ge hyu,h⟩)
          linarith [hv.1,le_abs_self y]
      dsimp only [F]
      rw [norm_mul]
      refine (mul_le_mul (logDeriv_right_cap χ y)
        (shifted_kernel_right_tail hx (hT0.trans_le hTy) (ht.trans (by linarith)))
        (norm_nonneg _) seriesCap_nonneg).trans_eq ?_
      dsimp only [C]; ring
    refine (norm_tail_le_reciprocalSquare (sharp_right_integrable χ hnp t hx)
      hT0 hu.2 hv.1 hC hdom).trans ?_
    have hh : (x+1)^3/T ≤ 1 := (div_le_iff₀ hT0).mpr (by simpa using hX3)
    calc
      C*(2/T) = (16*seriesCap)*((x+1)^3/T) := by dsimp only [C]; ring
      _ ≤ (16*seriesCap)*1 := mul_le_mul_of_nonneg_left hh (by positivity [seriesCap_nonneg])
      _ = _ := mul_one _
  have hRes : ‖rectangleBoundary (1/4) 2 u v F / (2*Real.pi*I)‖ ≤
      Real.sqrt (x+1)*(shortZeroConstant*L^2) := by
    have he := shifted_rectangle_bound χ hp hnp hx (by norm_num : (0:ℝ)<1/4)
      (by norm_num : (1/4:ℝ)<1/2) (by norm_num : (1:ℝ)<2) hu0 hv0
      (show 2 ≤ 3*T by linarith) (show |t| ≤ 3*T by linarith) hulo hvhi hGRH hsafe
    refine he.trans ?_
    have ha : 0 < 4*(q:ℝ)*(3*T) := by positivity
    have hlp : 0 ≤ Real.log (4*(q:ℝ)*(3*T)) := Real.log_nonneg (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)])
    have hll : Real.log (4*(q:ℝ)*(3*T)) ≤ L := Real.log_le_log ha (by
      nlinarith [show 0 ≤ (q:ℝ)*T by positivity])
    unfold shortZeroConstant
    gcongr
  have hr := sharp_sum_error_of_rectangle F False (x:=0) (a:=1/4) (b:=2) (u:=u) (v:=v)
    (by simpa only [F,rightLine,Complex.ofReal_ofNat] using sharp_as_right_integral χ hnp t hm)
    (by simpa using hRes)
    (by simpa only [F,rightLine,Complex.ofReal_ofNat] using hTail)
    (by simpa only [lineAt] using hLeft)
    (by simpa only [lineAt] using hHor u (.inl rfl))
    (by simpa only [lineAt] using hHor v (.inr rfl))
  simp only [if_false,sub_zero] at hr
  apply hr.trans
  have hs : 1 ≤ Real.sqrt (x+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hL2 : 1 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hS : 1 ≤ Real.sqrt (x+1)*L^2 := by nlinarith only [hs,hL2,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hL2)]
  have he₁ := mul_le_mul_of_nonneg_left hS (show 0 ≤ 16*seriesCap+1 by positivity [seriesCap_nonneg])
  have he₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 8*H*L^2 by positivity)
  change _ ≤ (shortZeroConstant + 16*seriesCap + 10*K + 8*H + 1) * (Real.sqrt (x+1)*L^2)
  nlinarith only [he₁,he₂]

end
end BlueShortPrimeTwist

end

section

open Complex ArithmeticFunction DirichletCharacter Finset
open scoped BigOperators Classical

namespace BlueShortPrimeTwist
noncomputable section

def primeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then twistedCoeff χ t n else 0

theorem primeFactors_card_le_log {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2 : ℕ)^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hreal : (2 : ℝ)^n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast hpow
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal

theorem primeCoeff_prefix_close {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {m : ℕ} (hm : 0 < m) :
    ‖(∑ n ∈ range (m+1), primeCoeff χ t n)-(∑ n ∈ range (m+1), twistedCoeff χ t n)‖
      ≤ 2*Real.sqrt m*Real.log m := by
  let g (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range (m+1), ‖primeCoeff χ t n-twistedCoeff χ t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ range (m+1), g n := by
      refine sum_le_sum fun n _ => ?_
      by_cases hp : n.Prime
      · simp [g,primeCoeff,hp]
      · simp only [g,primeCoeff,hp,if_false,zero_sub,norm_neg,twistedCoeff,baseCoeff,
          norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg (vonMangoldt_nonneg (n:=n))]
        exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
    _ = Chebyshev.psi m-Chebyshev.theta m := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
      have hset : range (m+1) = insert 0 (Ioc 0 m) := by ext k; simp
      rw [hset,sum_insert (by simp)]
      simp only [g,Nat.not_prime_zero,if_false,ArithmeticFunction.map_zero,zero_add]
      refine sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> simp [hp]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hm)

def primeUnweight (n : ℕ) : ℝ := (Real.log (max n 2 : ℕ))⁻¹

theorem primeUnweight_nonneg (n : ℕ) : 0 ≤ primeUnweight n := by
  unfold primeUnweight
  have h : (2:ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast le_max_right n 2
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

theorem primeUnweight_antitone : Antitone primeUnweight := by
  intro i j hij
  unfold primeUnweight
  have hi : (2:ℝ) ≤ (max i 2 : ℕ) := by exact_mod_cast le_max_right i 2
  apply inv_anti₀ (Real.log_pos (by linarith))
  exact Real.log_le_log (by linarith) (by exact_mod_cast max_le_max_right 2 hij)

theorem primeCoeff_unweight_point {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    primeUnweight n • primeCoeff χ t n = if n.Prime then χ (n:ZMod q)*phase t n else 0 := by
  by_cases hp : n.Prime
  · have hn : 1 < (n:ℝ) := by exact_mod_cast hp.one_lt
    have hl : (Real.log (n:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hn).ne'
    simp only [primeUnweight,primeCoeff,hp,if_true,twistedCoeff,baseCoeff,
      ArithmeticFunction.vonMangoldt_apply_prime hp,max_eq_left hp.two_le,Complex.real_smul,Complex.ofReal_inv]
    field_simp
  · simp [primeCoeff,hp]

theorem antitone_weighted_range_bound (a : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w)
    (hwn : ∀ n, 0 ≤ w n) {M : ℕ} {B : ℝ}
    (hB : ∀ j ≤ M, ‖∑ i ∈ range (j+1), a i‖ ≤ B) :
    ‖∑ i ∈ range (M+1), w i • a i‖ ≤ B*w 0 := by
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  have hdiff (i : ℕ) : w (i+1) ≤ w i := hw (Nat.le_succ i)
  calc
    _ ≤ ‖w M • ∑ i ∈ range (M+1),a i‖+
      ∑ i ∈ range M, ‖(w (i+1)-w i) • ∑ j ∈ range (i+1),a j‖ :=
      (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _))
    _ ≤ w M*B+∑ i ∈ range M,(w i-w (i+1))*B := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hwn M)]
        exact mul_le_mul_of_nonneg_left (hB M le_rfl) (hwn M)
      · refine sum_le_sum fun i hi => ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hdiff i)),neg_sub]
        exact mul_le_mul_of_nonneg_left (hB i (Nat.le_of_lt (mem_range.mp hi)))
          (sub_nonneg.mpr (hdiff i))
    _ = B*w 0 := by
      rw [←sum_mul,Finset.sum_range_sub']
      ring

theorem prime_prefix_unweight_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {m : ℕ} {B : ℝ}
    (hB : ∀ j ≤ m, ‖∑ n ∈ range (j+1), primeCoeff χ t n‖ ≤ B) :
    ‖∑ n ∈ (range (m+1)).filter Nat.Prime, χ (n:ZMod q)*phase t n‖ ≤ B/Real.log 2 := by
  rw [sum_filter]
  simp_rw [←primeCoeff_unweight_point]
  simpa [primeUnweight,div_eq_mul_inv] using
    antitone_weighted_range_bound (primeCoeff χ t) primeUnweight primeUnweight_antitone
      primeUnweight_nonneg hB

theorem prime_changeLevel_cost {q d lo hi : ℕ} [NeZero q] [NeZero d]
    (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (t : ℝ) :
    ‖(∑ p ∈ (Icc lo hi).filter Nat.Prime, (χ.changeLevel hd) (p:ZMod q)*phase t p)-
       (∑ p ∈ (Icc lo hi).filter Nat.Prime, χ (p:ZMod d)*phase t p)‖
      ≤ (q.primeFactors.card : ℝ) := by
  let P := (Icc lo hi).filter Nat.Prime
  let B := P.filter (fun p => ¬p.Coprime q)
  let δ (p : ℕ) := (χ.changeLevel hd) (p:ZMod q)*phase t p-χ (p:ZMod d)*phase t p
  have hB : B ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hpP,hc⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hpP).2
    exact hprime.mem_primeFactors (by by_contra h; exact hc (hprime.coprime_iff_not_dvd.mpr h))
      (NeZero.ne q)
  have hsupport : ∑ p ∈ B, δ p = ∑ p ∈ P, δ p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hc : p.Coprime q := by by_contra hc; exact hn (mem_filter.mpr ⟨hp,hc⟩)
    have he : (χ.changeLevel hd) (p:ZMod q)=χ (p:ZMod d) := by
      simpa using χ.changeLevel_eq_cast_of_dvd' hd (show IsCoprime (p:ℤ) (q:ℤ) from hc.cast)
    simp [δ,he]
  rw [←sum_sub_distrib]
  change ‖∑ p ∈ P,δ p‖ ≤ _
  rw [←hsupport]
  calc
    _ ≤ ∑ p ∈ B, ‖δ p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ B,(1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hc := (mem_filter.mp hp).2
      have hz := MulChar.map_nonunit (χ.changeLevel hd) (mt (ZMod.isUnit_iff_coprime p q).mp hc)
      simp only [δ,hz,zero_mul,zero_sub,norm_neg,norm_mul,phase_norm,mul_one]
      exact χ.norm_le_one _
    _ = (B.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hB


end
end BlueShortPrimeTwist

end

section

open Complex ArithmeticFunction DirichletCharacter Finset
open scoped BigOperators Classical

namespace BlueShortPrimeTwist
noncomputable section

def IsDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def shortWeightedConst : ℝ := 72*shortPrimitiveConstant+4

theorem shortWeightedConst_pos : 0 < shortWeightedConst := by
  unfold shortWeightedConst
  positivity [shortPrimitiveConstant_pos]

theorem short_primitive_weighted_prefix
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (hnp : χ ≠ 1)
    (hGRH : IsDirichletGRH) {X Y t : ℝ} (hX : 2 ≤ X)
    (hd : (d:ℝ) ≤ X) (hY : 1/2 ≤ Y) (hYX : Y ≤ 16*X) (ht : |t| ≤ 2*X^4)
    {m : ℕ} (hm : (m:ℝ) ≤ 2*Y) :
    ‖∑ n ∈ range (m+1), primeCoeff χ t n‖ ≤
      shortWeightedConst * (Real.sqrt Y*(Real.log (64*X))^2) := by
  let U := 64*X
  let L := Real.log U
  have hU : 4 ≤ U := by dsimp [U]; linarith
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hU
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    change 1 ≤ Real.log U
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  by_cases hm0 : m=0
  · subst m
    simp only [zero_add,sum_range_one,primeCoeff,Nat.not_prime_zero,if_false,norm_zero]
    positivity [shortWeightedConst_pos]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hmpos
  let T := U^4
  have hU32 : 32*X+1 ≤ U := by dsimp [U]; linarith
  have hmt : ((m:ℝ)+1)^4 ≤ T := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hT : 2 ≤ T := by
    exact (by norm_num : (2:ℝ) ≤ 4^4).trans (pow_le_pow_left₀ (by norm_num) hU 4)
  have htt : |t| ≤ T/2 := by
    have hh : (2*X)^4 ≤ T := pow_le_pow_left₀ (by positivity) (by dsimp [U]; linarith) _
    linarith only [show (2*X)^4=16*X^4 by ring,hh,ht,pow_nonneg (show 0≤X by linarith) 4]
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hlog : Real.log (16*(d:ℝ)*T) ≤ 6*L := by
    have hh : 16*(d:ℝ) ≤ U^2 := by
      calc
        _ ≤ U := by dsimp [U]; linarith
        _ ≤ U^2 := by nlinarith only [hU,mul_nonneg (show 0≤U by linarith) (show 0≤U-1 by linarith)]
    have hu6 : 16*(d:ℝ)*T ≤ U^6 := by
      calc
        _ ≤ U^2*T := mul_le_mul_of_nonneg_right hh (by dsimp [T]; positivity)
        _ = _ := by dsimp only [T]; ring
    simpa only [Real.log_pow, Nat.cast_ofNat,L] using Real.log_le_log (by positivity) hu6
  have hlog0 : 0 ≤ Real.log (16*(d:ℝ)*T) := Real.log_nonneg (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0≤T by linarith)])
  have hlogs : (Real.log (16*(d:ℝ)*T))^2 ≤ 36*L^2 := by
    calc
      _ ≤ (6*L)^2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = _ := by ring
  have hs : Real.sqrt ((m:ℝ)+1) ≤ 2*Real.sqrt Y := by
    have hh : (m:ℝ)+1 ≤ 4*Y := by linarith
    have h := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num] at h
  have hsm : Real.sqrt m ≤ 2*Real.sqrt Y :=
    (Real.sqrt_le_sqrt (by linarith : (m:ℝ) ≤ (m:ℝ)+1)).trans hs
  have hlogm : Real.log m ≤ L := Real.log_le_log hmr (by linarith)
  have hLL : L ≤ L^2 := by nlinarith only [hL,mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
  have hbase := primitive_sharp_shifted χ hp hnp (hGRH d χ) hmpos hT htt hmt
  have hmain : ‖∑ n ∈ range (m+1), twistedCoeff χ t n‖ ≤
      72*shortPrimitiveConstant*(Real.sqrt Y*L^2) := by
    refine hbase.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul hs hlogs (sq_nonneg _) (by positivity)) shortPrimitiveConstant_pos.le).trans_eq ?_)
    ring
  have herr : ‖(∑ n ∈ range (m+1), primeCoeff χ t n)-(∑ n ∈ range (m+1), twistedCoeff χ t n)‖ ≤
      4*(Real.sqrt Y*L^2) := by
    refine (primeCoeff_prefix_close χ t hmpos).trans ?_
    calc
      _ ≤ (2*(2*Real.sqrt Y))*L^2 := by
        have hlm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hmpos)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsm (by norm_num)) (hlogm.trans hLL)
          hlm (by positivity)
      _ = _ := by ring
  let A := ∑ n ∈ range (m+1),primeCoeff χ t n
  let B := ∑ n ∈ range (m+1),twistedCoeff χ t n
  change ‖A‖ ≤ _
  rw [←sub_add_cancel A B]
  exact (norm_add_le _ _).trans ((add_le_add herr hmain).trans_eq (by
    unfold shortWeightedConst; ring))

theorem short_primitive_prime_interval {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (hnp : χ ≠ 1)
    (hGRH : IsDirichletGRH) {X Y t : ℝ} (hX : 2 ≤ X)
    (hd : (d:ℝ) ≤ X) (hY : 1/2 ≤ Y) (hYX : Y ≤ 16*X) (ht : |t| ≤ 2*X^4)
    {lo hi : ℕ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi : (hi:ℝ) ≤ 2*Y) :
    ‖∑ n ∈ (Icc lo hi).filter Nat.Prime,χ (n:ZMod d)*phase t n‖ ≤
      (2*shortWeightedConst/Real.log 2)*(Real.sqrt Y*(Real.log (64*X))^2) := by
  let B := shortWeightedConst*(Real.sqrt Y*(Real.log (64*X))^2)
  let a (n : ℕ) := if n.Prime then χ (n:ZMod d)*phase t n else 0
  have hP (m : ℕ) (hm : m ≤ hi) : ‖∑ n ∈ range (m+1),a n‖ ≤ B/Real.log 2 := by
    rw [←sum_filter]
    refine prime_prefix_unweight_bound χ t (fun j hj => ?_)
    have hjhi : (j:ℝ) ≤ (hi:ℝ) := by exact_mod_cast hj.trans hm
    exact short_primitive_weighted_prefix χ hp hnp hGRH hX hd hY hYX ht (hjhi.trans hhi)
  have hI : Icc lo hi = Ico lo (hi+1) := by ext j; simp
  have h := sum_range_add_sum_Ico a (show lo ≤ hi+1 by omega)
  have hIeq : ∑ n ∈ Icc lo hi,a n = (∑ n ∈ range (hi+1),a n)-(∑ n ∈ range lo,a n) := by
    rw [hI,←h]
    abel
  have hLo := hP (lo-1) (by omega)
  rw [show lo-1+1=lo by omega] at hLo
  rw [sum_filter]
  change ‖∑ n ∈ Icc lo hi,a n‖ ≤ _
  rw [hIeq]
  exact (norm_sub_le _ _).trans ((add_le_add (hP hi le_rfl) hLo).trans_eq (by dsimp [B]; ring))

theorem short_log2_absorbed {ν X : ℝ} (hν : 0 < ν) (hX : 2 ≤ X) :
    (Real.log (64*X))^2 ≤ ((64:ℝ)^ν/(ν/2)^2)*X^ν := by
  have h := Real.log_le_rpow_div (x:=64*X) (ε:=ν/2) (by positivity) (by positivity)
  have h0 : 0 ≤ Real.log (64*X) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (((64*X)^(ν/2))/(ν/2))^2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by
      rw [div_pow,←Real.rpow_natCast ((64*X)^(ν/2)) 2,
        ←Real.rpow_mul (by positivity : 0 ≤ 64*X)]
      norm_num
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

theorem short_side_prime_twist_grh (hGRH : IsDirichletGRH) :
    ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧
      ∀ (X q v lo hi : ℕ) [NeZero q] (Y t : ℝ) (χ : DirichletCharacter ℂ q),
        2 ≤ X → 1 ≤ v → v ≤ 2*X → q ≤ X → χ ≠ 1 →
        1/2 ≤ Y → Y ≤ 16*(X : ℝ) → Y ≤ (lo : ℝ) → (hi : ℝ) ≤ 2*Y →
        |t| ≤ 2*(X : ℝ)^4 →
        ‖∑ p ∈ (Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
          χ (p : ZMod q)*phase t p‖ ≤ C*Real.sqrt Y*(X : ℝ)^ν := by
  intro ν hν
  let C₀ := (2*shortWeightedConst+4)/Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [shortWeightedConst_pos]
  let C := C₀*((64:ℝ)^ν/(ν/2)^2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro X q v lo hi hq Y t χ hX hv hvX hqX hχ hY hYX hlo hhi ht
  have hXR : (2:ℝ) ≤ X := by exact_mod_cast hX
  by_cases hh : lo ≤ hi
  swap
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hh),filter_empty,sum_empty,norm_zero]
    positivity
  have hlo0 : 0 < lo := by
    by_contra! hzero
    have hz : lo=0 := by omega
    simp [hz] at hlo
    linarith
  let L := Real.log (64*(X:ℝ))
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ) ≤ 64*(X:ℝ) by linarith)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    change 1 ≤ Real.log (64*(X:ℝ))
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have hs : 1/2 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hLL : L ≤ L^2 := by nlinarith only [hL,mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
  have hlogcost : L ≤ 2*(Real.sqrt Y*L^2) := by
    have hg := mul_le_mul_of_nonneg_right hs (sq_nonneg L)
    linarith
  have hcard (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ 64*(X:ℝ)) :
      (n.primeFactors.card:ℝ) ≤ (2/Real.log 2)*(Real.sqrt Y*L^2) := by
    have hc := primeFactors_card_le_log hn
    have hl : Real.log (n:ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hn) hnX
    exact hc.trans (((div_le_div_of_nonneg_right (hl.trans hlogcost) hlog2.le)).trans_eq (by ring))
  have hqR : (q:ℝ) ≤ X := by exact_mod_cast hqX
  have hvR : (v:ℝ) ≤ 2*X := by exact_mod_cast hvX
  let d := χ.conductor
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)
  letI : NeZero d := ⟨hdpos.ne'⟩
  have hdX : (d:ℝ) ≤ X := (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level :
    (d:ℝ) ≤ q).trans hqR
  let ψ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro h
    apply hχ
    have h' := (DirichletCharacter.changeLevel_eq_one_iff (χ:=ψ) χ.conductor_dvd_level).mpr h
    simpa only [ψ,χ.changeLevel_primitiveCharacter] using h'
  have hp := short_primitive_prime_interval ψ χ.primitiveCharacter_isPrimitive hψ hGRH
    hXR hdX hY hYX ht hlo0 hh hhi
  have hdif := prime_changeLevel_cost (lo:=lo) (hi:=hi) χ.conductor_dvd_level ψ t
  simp only [ψ,χ.changeLevel_primitiveCharacter] at hdif
  let A := ∑ n ∈ (Icc lo hi).filter Nat.Prime,χ (n:ZMod q)*phase t n
  let B := ∑ n ∈ (Icc lo hi).filter Nat.Prime,ψ (n:ZMod d)*phase t n
  have hA : ‖A‖ ≤ (2*shortWeightedConst/Real.log 2)*(Real.sqrt Y*L^2) +
      (q.primeFactors.card:ℝ) := by
    rw [←sub_add_cancel A B]
    exact (norm_add_le _ _).trans ((add_le_add hdif hp).trans_eq (by ring))
  have hmask := remove_mask_cost (lo:=lo) (hi:=hi) (show v≠0 by omega) χ t
  calc
    _ ≤ ‖A‖+(v.primeFactors.card:ℝ) := hmask
    _ ≤ C₀*(Real.sqrt Y*L^2) := by
      refine (add_le_add (hA.trans (add_le_add (le_refl _)
        (hcard q (NeZero.pos q) (by linarith))))
        (hcard v (by omega) (by linarith))).trans_eq ?_
      dsimp only [C₀]
      ring
    _ ≤ C₀*(Real.sqrt Y*(((64:ℝ)^ν/(ν/2)^2)*(X:ℝ)^ν)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (short_log2_absorbed hν hXR)
        (Real.sqrt_nonneg _)) hC₀.le
    _ = _ := by dsimp only [C]; ring


end
end BlueShortPrimeTwist

end

open scoped BigOperators Classical

theorem Conjectures.Goldbach.AlpogeWangShortSidePrimeTwistGrh : (
by
  classical
  exact
    let phase := fun (t : ℝ) (n : ℕ) =>
      Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧
      ∀ (X q v lo hi : ℕ) [NeZero q] (Y t : ℝ) (χ : DirichletCharacter ℂ q),
        2 ≤ X → 1 ≤ v → v ≤ 2*X → q ≤ X → χ ≠ 1 →
        1/2 ≤ Y → Y ≤ 16*(X : ℝ) → Y ≤ (lo : ℝ) → (hi : ℝ) ≤ 2*Y →
        |t| ≤ 2*(X : ℝ)^4 →
        ‖∑ p ∈ (Finset.Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
          χ (p : ZMod q)*phase t p‖ ≤ C*Real.sqrt Y*(X : ℝ)^ν
) := by
  exact BlueShortPrimeTwist.short_side_prime_twist_grh
