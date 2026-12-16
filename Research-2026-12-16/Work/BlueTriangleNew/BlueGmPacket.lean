import BlueGmSmooth
open AnalyticNumberTheory.RiemannZeta BlueGmExact GoldbachR581 MGWLS
open scoped ContDiff
namespace BlueGmSmooth
noncomputable section
set_option maxHeartbeats 1300000

def band (a b : ℝ) := Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊

lemma finite (g : ℝ → ℝ) {a b : ℝ} (hs : tsupport g ⊆ Set.Icc a b) (ha : 0 < a) :
    mangoldtSum principal g = ∑ n ∈ band a b,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (g (Real.log (n:ℝ)) : ℂ) := by
  rw [mangoldtSum,tsum_eq_sum (s := band a b)]
  · simp
  intro n hn
  have hz : g (Real.log (n:ℝ)) = 0 := by
    by_contra he
    have hv : Real.log (n:ℝ) ∈ Set.Icc a b := hs (subset_tsupport g he)
    have hn' : n ≠ 0 := by
      intro h0
      have hh := hv.1
      rw [h0, Nat.cast_zero,Real.log_zero] at hh
      linarith
    have h0 : 0 < (n:ℝ) := by positivity
    apply hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((Real.le_log_iff_exp_le h0).mp hv.1),
      Nat.le_floor ((Real.log_le_iff_le_exp h0).mp hv.2)⟩
  simp [hz]

def tilt (u : ℝ) : ℂ := -1/2 - u*Complex.I
def poly (f : ℝ → ℝ) (a b u : ℝ) :=
  ∑ n ∈ band a b, (ArithmeticFunction.vonMangoldt n : ℂ) * (f (Real.log (n:ℝ)) : ℂ)
    * Complex.exp (tilt u * (Real.log (n:ℝ):ℂ))

lemma finite_tilt (f : ℝ → ℝ) {a b : ℝ} (hs : tsupport f ⊆ Set.Icc a b) (ha : 0 < a)
    (u : ℝ) : mangoldtSum principal (waveR f (tilt u)) +
      mangoldtSum principal (waveI f (tilt u))*Complex.I = poly f a b u := by
  rw [finite _ ((suppR f _).trans hs) ha,finite _ ((suppI f _).trans hs) ha,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold waveR waveI
  simp only [Complex.ofReal_mul]
  linear_combination (ArithmeticFunction.vonMangoldt n : ℂ) * (f (Real.log (n:ℝ)) : ℂ) *
    Complex.re_add_im (Complex.exp (tilt u * (Real.log (n:ℝ):ℂ)))

def zpacket (f : ℝ → ℝ) (γ u : ℝ) :=
  laplaceTransform f (((γ-u:ℝ):ℂ) * Complex.I)

theorem packet (hRH : RHyp) (Z : ZetaZeroEnumeration)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hs : tsupport f ⊆ Set.Icc a b) (ha : 0 < a) (u : ℝ) :
    Summable (fun n => laplaceTransform f (tr n+tilt u)) ∧
    Summable (fun n => zpacket f (Z.zero n).im u) ∧
    poly f a b u = laplaceTransform f (1+tilt u) -
      (∑' n, laplaceTransform f (tr n+tilt u)) - ∑' n, zpacket f (Z.zero n).im u := by
  have hz (n : ℕ) : Z.zero n + tilt u = (((Z.zero n).im-u:ℝ):ℂ)*Complex.I := by
    obtain ⟨hz,hr,hl⟩ := mem_criticalStripZeros.mp (Z.mem_strip n)
    have he := hRH (Z.zero n) hr hl hz
    apply Complex.ext <;> simp [tilt,he] <;> ring
  have main := shifted Z hf hs ha (tilt u)
  rw [finite_tilt f hs ha] at main
  simp_rw [hz] at main
  exact main

#print axioms packet
end
end BlueGmSmooth

