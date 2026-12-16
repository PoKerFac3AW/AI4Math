import BlueRHBase
/-!
Adapted from the Mathlib-based Goldbach proof RhShortIntervalLarge.lean,
retaining the RH zero sums and rigorous Fatou argument, but freeing δ and
using the true logarithmic spectral cost instead of specializing δ to x.
-/
open MeasureTheory Complex Filter Set Finset Chebyshev
open scoped Topology
namespace GoldbachShortInterval
noncomputable section

theorem freeWidth_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/10000000000000)
    {x η : ℝ} (hx : 1100000000000000000 ≤ x) (hη : 0<η) (hη' : η ≤ 1/1000) :
    (∫ y : ℝ in 1..x, ‖smoothedZeroPolynomial S (δ) η y‖^2) ≤
      2.23 * δ * (Real.log (2.0001/δ))^2 * x^2 := by
  let C := zetaZeroCopies S
  let a (i : (_:ℂ) × ℕ) := zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1
  let w (i : (_:ℂ) × ℕ) := ∑ j ∈ C, zeroPoissonKernel (i.1.im-j.1.im)
  let A (i : (_:ℂ) × ℕ) := zeroIncrementMajorant δ i.1.im
  have hr (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re = 1/2 := by
    obtain ⟨hpos,h1,hz⟩ := hS ρ hρ
    apply hRH ρ hz
    · rintro ⟨n,hn⟩
      have he := congrArg Complex.re hn
      norm_num [Complex.mul_re] at he
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro h; simp [h] at h1
  have hrC (i) (hi : i∈C) : i.1.re=1/2 := hr i.1 (Finset.mem_sigma.mp hi).1
  have heq (y : ℝ) : smoothedZeroPolynomial S δ η y = ∑ i ∈ C, a i * (y:ℂ)^i.1 := by
    change _ = ∑ i ∈ zetaZeroCopies S, (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ) i.1
    rw [sum_zetaZeroCopies S (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ)]
    simp only [nsmul_eq_mul,smoothedZeroPolynomial]
  have hφ := critical_line_physical_energy_le C a (fun i => i.1) hrC (by linarith : 1≤x)
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i∈C) : ‖a i‖^2 ≤ 1.001^2 * A i^2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖^2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001:ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs := increment_spectral_sum C (fun i => i.1.im) hd hu
    (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
  change (∑ i ∈ C, A i^2*w i) ≤ _ at hs
  have hb : (∑ i ∈ C, ‖a i‖^2*w i) ≤ 1.001^2*(2.22*δ*(Real.log (2.0001/δ))^2) := calc
    _ ≤ ∑ i ∈ C, 1.001^2 * (A i^2*w i) := sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  change _ ≤ x^2*(∑ i ∈ C, ‖a i‖^2*w i) at hφ
  apply hφ.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg x)).trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log (2.0001/δ)))) (sq_nonneg x)]




theorem freeWidth_centered_error {x y δ : ℝ} (hx : 1100000000000000000 ≤ x)
    (hy : x/100 ≤ y) (hy' : y ≤ x) (hδ : 0≤δ) (hδ' : δ≤1)
    (hZ : ∀ t : ℝ, ‖logDeriv riemannZeta (⟨-1/2,t⟩ : ℂ)‖ ≤ 1000*Real.log (2+|t|)) :
    ‖((Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y:ℝ):ℂ) + smoothedZeroLimit (1/(4*x)) δ y‖
      ≤ 8*Real.log x := by
  let η := 1/(4*x)
  let E := (smoothPsi η ((1+δ)*y)-smoothPsi η y) - (Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y)
  let J := (1/(2*Real.pi):ℝ) • ∫ t : ℝ, smoothedLeftIntegrand η δ y t
  have hx₀ : 0<x := by linarith
  have hy₀ : 0<y := by linarith
  have he : |E| ≤ Real.log (2*x+1) := smoothPsi_increment_error hx₀ hy₀ hδ (by
    nlinarith only [mul_le_mul_of_nonneg_right hδ' hy₀.le,hy'])
  have hJ : ‖J‖ ≤ 120 := smoothedLeftIntegral_le hx hy hδ hZ
  have hη : 0≤η := by dsimp [η]; positivity
  have hsize : δ*y*η/2 ≤ 1 := by
    dsimp only [η]
    rw [mul_one_div]
    have hh := mul_le_mul_of_nonneg_right hδ' hy₀.le
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hlog : Real.log (2*x+1) ≤ Real.log x+2 := by
    have h := Real.log_le_log (by positivity : 0<2*x+1) (show 2*x+1 ≤ x*3 by linarith)
    rw [Real.log_mul hx₀.ne' (by norm_num)] at h
    linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1≤3) 20
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have hL : 20≤Real.log x := (Real.le_log_iff_exp_le hx₀).2 (by linarith only [hpow,hx])
  have hid : ((Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y:ℝ):ℂ) + smoothedZeroLimit η δ y =
      -(E:ℂ) + ((δ*y*η/2 : ℝ):ℂ) + J := by
    unfold smoothedZeroLimit
    dsimp only [E,J]
    push_cast
    ring
  change ‖_ + smoothedZeroLimit η δ y‖ ≤ _
  rw [hid]
  calc
    _ ≤ ‖-(E:ℂ)‖ + ‖((δ*y*η/2:ℝ):ℂ)‖ + ‖J‖ := (norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0≤δ*y*η/2)]
      linarith only [he,hJ,hsize,hlog,hL]

/-- The local almost-everywhere input for the second-moment limiting argument. -/
theorem freeWidth_ae (hRH : RiemannHypothesis) {x δ : ℝ}
    (hx : 1100000000000000000 ≤ x) (hδ : 0≤δ) (hδ' : δ≤1)
    {u v : ℕ → ℝ} (hul : Tendsto u atTop atBot) (hvl : Tendsto v atTop atTop)
    (hu : ∀ n, u n<0) (hv : ∀ n, 0<v n)
    (hsafe : ∀ n (z : ℂ), z.re=1/2 → riemannZeta z=0 → z.im≠u n ∧ z.im≠v n)
    (hZ : ∀ t : ℝ, ‖logDeriv riemannZeta (⟨-1/2,t⟩ : ℂ)‖ ≤ 1000*Real.log (2+|t|))
    (hH₁ : ∀ y ∈ Icc (x/100) x, Tendsto (fun n => smoothedHorizontal (1/(4*x)) δ y (u n))
      atTop (𝓝 0))
    (hH₂ : ∀ y ∈ Icc (x/100) x, Tendsto (fun n => smoothedHorizontal (1/(4*x)) δ y (v n))
      atTop (𝓝 0)) :
    ∀ᵐ y ∂volume.restrict (Icc (x/100) x),
      Tendsto (fun n => smoothedZeroPolynomial (smoothedZeroCut (u n) (v n)) δ (1/(4*x)) y)
        atTop (𝓝 (smoothedZeroLimit (1/(4*x)) δ y)) ∧
      ‖((Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y:ℝ):ℂ) + smoothedZeroLimit (1/(4*x)) δ y‖
        ≤ 8*Real.log x := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a:=x/100) (b:=x))] with y hy
  exact ⟨smoothedZeroPolynomial_tendsto hRH hx hy.1 hδ hul hvl hu hv hsafe hZ (hH₁ y hy) (hH₂ y hy),
    freeWidth_centered_error hx hy.1 hy.2 hδ hδ' hZ⟩




lemma delta_penalty {x δ : ℝ} (hx : 0 < x) (hd : 0<δ) (hu : δ ≤ 1/10000000000000)
    (hfit : 1 ≤ δ*x) :
    21*(8*Real.log x)^2*x ≤ 14000*(δ*(Real.log (2.0001/δ))^2*x^2) := by
  have big : 1 ≤ Real.log (2.0001/δ) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hd.le]
  have fg : 0 ≤ Real.log (δ*x) := Real.log_nonneg hfit
  have sg : Real.log (δ*x)^2 ≤ 4*(δ*x) := by
    have hp : 0 < δ*x := by positivity
    have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
    rw [Real.log_sqrt hp.le] at a
    have b : Real.log (δ*x) ≤ 2*Real.sqrt (δ*x) := by linarith
    nlinarith [pow_le_pow_left₀ fg b 2, Real.sq_sqrt hp.le]
  have hlog : Real.log x ≤ Real.log (2.0001/δ) + Real.log (δ*x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log hx
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
    linarith
  have x1 : 1 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hu hx.le]
  have lb : (Real.log x)^2 ≤ 10 * (δ*x) * (Real.log (2.0001/δ))^2 := by
    have a := pow_le_pow_left₀ (Real.log_nonneg x1) hlog 2
    have b := mul_le_mul_of_nonneg_left (one_le_pow₀ big (n:=2)) (show 0 ≤ δ*x by positivity)
    have c := mul_le_mul_of_nonneg_right hfit (sq_nonneg (Real.log (2.0001/δ)))
    nlinarith only [a,b,c,sg,sq_nonneg (Real.log (2.0001/δ)-Real.log (δ*x))]
  nlinarith only [mul_le_mul_of_nonneg_right lb hx.le, show 0 ≤ δ * (Real.log (2.0001/δ))^2 * x^2 by positivity]

theorem freeWidth_moment {x d : ℝ} (hd : 0 < d) (hu : d ≤ 1/10000000000000)
    (hfit : 1 ≤ d*x) (hx : 1100000000000000000 ≤ x)
    (P : ℕ → ℝ → ℂ) (L : ℝ → ℂ) (hcont : ∀ n, Continuous (P n))
    (hpoly : ∀ n, (∫ y : ℝ in 1..x, ‖P n y‖^2) ≤
      2.23 * d * (Real.log (2.0001/d))^2 * x^2)
    (hlocal : ∀ᵐ y ∂volume.restrict (Icc (x/100) x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((psi ((1+d)*y)-psi y-d*y : ℝ) : ℂ) + L y‖ ≤ 8*Real.log x) :
    (∫ y : ℝ in x/100..x, (psi ((1+d)*y)-psi y-d*y)^2) ≤
      15000 * d * x^2 * (Real.log (2.0001/d))^2 := by
  let e := 8*Real.log x
  let t := x/100
  let m := volume.restrict (Ioc t x)
  let E (y : ℝ) := psi ((1+d)*y)-psi y-d*y
  let G (n : ℕ) (y : ℝ) := 1.05*‖P n y‖^2+21*e^2
  let major (y : ℝ) := 1.05*‖L y‖^2+21*e^2
  let A := d*(Real.log (2.0001/d))^2*x^2
  have hx₀ : 0 ≤ x := by linarith
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hI (n : ℕ) : Continuous (G n) := by dsimp [G]; fun_prop (disch := exact hcont _)
  have hdom (n : ℕ) : (∫ y : ℝ in t..x, ‖P n y‖^2) ≤ 2.23*A := by
    apply (intervalIntegral.integral_mono_interval ht₁ htx le_rfl
      (Eventually.of_forall fun _ => sq_nonneg _) ((hcont n).norm.pow 2 |>.intervalIntegrable 1 x)).trans
    simpa only [A,mul_assoc] using hpoly n
  have hpen : 21*e^2*x ≤ 14000*A := delta_penalty (by linarith) hd hu hfit
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 15000*A := by
    change (∫ y in Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have hi : IntervalIntegrable (fun y : ℝ => 1.05*‖P n y‖^2) volume t x :=
      (((hcont n).norm.pow 2).const_mul (1.05:ℝ)).intervalIntegrable t x
    have hc : IntervalIntegrable (fun _ : ℝ => 21*e^2) volume t x := intervalIntegrable_const
    dsimp only [G]
    rw [intervalIntegral.integral_add hi hc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have ht₀ : 0 ≤ t := by linarith
    nlinarith only [hdom n,hpen,mul_nonneg (sq_nonneg e) ht₀,hA]
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧ E y ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    refine ⟨((hy.1.norm.pow 2).const_mul (1.05:ℝ)).add_const _,?_⟩
    have htri : |E y| ≤ ‖L y‖+e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖+‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [show ‖((E y : ℝ) : ℂ)+L y‖ ≤ e from hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    dsimp only [major]
    nlinarith only [hs,sq_nonneg (‖L y‖-20*e)]
  have hFatou := integral_le_of_ae_limit_majorant (fun y => E y^2) major G
    (B := 15000*A) (by positivity) (psi_increment_sq_intervalIntegrable d t x).1
    (Eventually.of_forall fun _ => sq_nonneg _) (fun n => ((hI n).intervalIntegrable t x).1)
    (fun _ => Eventually.of_forall fun _ => by dsimp [G]; positivity) hbound hlim
  change (∫ y in t..x, E y^2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  apply hFatou.trans_eq
  dsimp only [A]
  ring



/-- Real arithmetic relative short-interval moment, uniform in a free width.
    No dependence on the fixed 61.5 log² x / x multiplier. -/
theorem RH_relative_moment (hRH : RiemannHypothesis) {x δ : ℝ}
    (hx : 1100000000000000000 ≤ x) (hd : 0 < δ) (hδ' : δ ≤ 1/10000000000000)
    (hfit : 1 ≤ δ*x) :
    (∫ y : ℝ in x/100..x, (Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y)^2) ≤
      15000 * δ * x^2 * (Real.log (2.0001/δ))^2 := by
  obtain ⟨u,v,hul,hvl,hu,hv,hsafe,hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  let η := 1/(4*x)
  have hx₀ : 0 < x := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1/1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ : 0 ≤ δ := hd.le
  have hlocal := freeWidth_ae hRH hx hδ (by linarith)
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).2)
  apply freeWidth_moment hd hδ' hfit hx
    (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
  · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
      (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  · intro n
    apply freeWidth_energy hRH (S n) _ hd hδ' hx hη hη'
    intro ρ hρ
    obtain ⟨hr,_,_,hz⟩ := mem_smoothedZeroCut.mp hρ
    exact ⟨by linarith,by linarith,hz⟩
  · exact hlocal



end
end GoldbachShortInterval
#print axioms GoldbachShortInterval.RH_relative_moment

