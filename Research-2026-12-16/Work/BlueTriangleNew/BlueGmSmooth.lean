import BlueGmReindex
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools BlueGmExact BlueGmZeta
open GoldbachR581 MeasureTheory Set
open scoped ContDiff
namespace BlueGmSmooth
noncomputable section
set_option maxHeartbeats 1300000

lemma generic_order (f : ℂ → ℂ) (z : ℂ) (hz : z ∈ CriticalStripZeros) :
    dirichletCriticalZeroTerm principal f z = (analyticOrderNatAt riemannZeta z : ℂ) * f z := by
  obtain ⟨_,h1,h2⟩ := mem_criticalStripZeros.mp hz
  rw [dirichletCriticalZeroTerm,ite_eq_left (show z.re ∈ Ioo (0:ℝ) 1 from ⟨h1,h2⟩),
    BlueGmZeta.order z h2, Int.cast_natCast]

lemma away (f : ℂ → ℂ) (z : ℂ) (hz : z ∉ CriticalStripZeros) :
    dirichletCriticalZeroTerm principal f z = 0 := by
  by_cases h : z.re ∈ Ioo (0:ℝ) 1
  · have hn : riemannZeta z ≠ 0 := fun he => hz (mem_criticalStripZeros.mpr ⟨he,h.1,h.2⟩)
    have ha : AnalyticAt ℂ riemannZeta z := by
      have ha' : AnalyticAt ℂ principal.LFunction z := analyticAt_dirichletL_of_regular_parameter
        (.inl (by intro he; have := h.2; norm_num [he] at this))
      simpa using ha'
    rw [dirichletCriticalZeroTerm,ite_eq_left h,BlueGmZeta.order z h.2,Int.cast_natCast]
    simp [analyticOrderNatAt,ha.analyticOrderAt_eq_zero.mpr hn]
  · rw [dirichletCriticalZeroTerm,ite_eq_right h]

def tr (n : ℕ) := dirichletTrivialZero principal n

theorem smooth (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) (ha : 0 < a) :
    Summable (fun n => laplaceTransform f (tr n)) ∧
    Summable (fun n => laplaceTransform f (Z.zero n)) ∧
    mangoldtSum principal f = laplaceTransform f 1 -
      (∑' n, laplaceTransform f (tr n)) - ∑' n, laplaceTransform f (Z.zero n) := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hm := summable_norm_laplace_dirichletTrivialZero principal
    (hf.continuous.integrable_of_hasCompactSupport hc)
    ((subset_tsupport _).trans (hs.trans Icc_subset_Ici_self)) ha
  obtain ⟨hi,he⟩ := BlueGmReindex.reindex Z _ _
    (summable_norm_laplace_dirichletCriticalZero principal hf hs)
    (generic_order _) (away _)
  have hu := mangoldtSum_eq_full_zero_sums primitive hf hs ha
  rw [ite_eq_left rfl,he] at hu
  exact ⟨hm.of_norm, hi.of_norm, hu⟩

def waveR (f : ℝ → ℝ) (z : ℂ) (y : ℝ) := f y * (Complex.exp (z*y)).re
def waveI (f : ℝ → ℝ) (z : ℂ) (y : ℝ) := f y * (Complex.exp (z*y)).im

lemma suppR (f : ℝ → ℝ) (z : ℂ) : tsupport (waveR f z) ⊆ tsupport f := by
  apply closure_mono
  intro y hy
  exact fun he => hy (by simp [waveR,he])

lemma suppI (f : ℝ → ℝ) (z : ℂ) : tsupport (waveI f z) ⊆ tsupport f := by
  apply closure_mono
  intro y hy
  exact fun he => hy (by simp [waveI,he])

lemma smoothR {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) : ContDiff ℝ ∞ (waveR f z) := by
  unfold waveR; simp only [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; fun_prop
lemma smoothI {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) : ContDiff ℝ ∞ (waveI f z) := by
  unfold waveI; simp only [Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; fun_prop

lemma transform_i {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z u : ℂ) :
    laplaceTransform (waveR f z) u + laplaceTransform (waveI f z) u * Complex.I =
      laplaceTransform f (u+z) := by
  have hi (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ tsupport f) :
      Integrable (fun y => (g y : ℂ)*Complex.exp (u*y)) := by
    apply (show Continuous (fun y => (g y : ℂ)*Complex.exp (u*y)) by fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport f) from hc)
    refine Set.Subset.trans ?_ hs
    intro y hy
    apply subset_tsupport g
    exact fun he => hy (by simp [he])
  have hr := hi _ (smoothR hf z) (suppR f z)
  have hu := hi _ (smoothI hf z) (suppI f z)
  unfold GoldbachR581.laplaceTransform
  rw [← integral_mul_const,← integral_add hr (hu.mul_const Complex.I)]
  apply integral_congr_ae
  filter_upwards with y
  unfold waveR waveI
  rw [add_mul,Complex.exp_add]
  push_cast
  linear_combination (f y:ℂ) * Complex.exp (u*y) * Complex.re_add_im (Complex.exp (z*y))

lemma translate_series {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : ℂ) (q : ℕ → ℂ)
    (hr : Summable fun n => laplaceTransform (waveR f z) (q n))
    (hi : Summable fun n => laplaceTransform (waveI f z) (q n)) :
    Summable (fun n => laplaceTransform f (q n+z)) ∧
    (∑' n, laplaceTransform f (q n+z)) =
      (∑' n, laplaceTransform (waveR f z) (q n)) +
      (∑' n, laplaceTransform (waveI f z) (q n))*Complex.I := by
  have hh := hr.hasSum.add (hi.hasSum.mul_right Complex.I)
  have ht := hh.congr_fun (g := fun n => laplaceTransform f (q n+z))
    (fun n => (transform_i hf hc _ _).symm)
  exact ⟨ht.summable,ht.tsum_eq⟩

theorem shifted (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) (ha : 0 < a) (z : ℂ) :
    Summable (fun n => laplaceTransform f (tr n+z)) ∧
    Summable (fun n => laplaceTransform f (Z.zero n+z)) ∧
    mangoldtSum principal (waveR f z) + mangoldtSum principal (waveI f z)*Complex.I =
      laplaceTransform f (1+z) - (∑' n, laplaceTransform f (tr n+z)) -
      ∑' n, laplaceTransform f (Z.zero n+z) := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  obtain ⟨hr1,hr2,hr⟩ := smooth Z (smoothR hf z) ((suppR f z).trans hs) ha
  obtain ⟨hi1,hi2,hi⟩ := smooth Z (smoothI hf z) ((suppI f z).trans hs) ha
  obtain ⟨ht,et⟩ := translate_series hf hc z tr hr1 hi1
  obtain ⟨hz,ez⟩ := translate_series hf hc z Z.zero hr2 hi2
  refine ⟨ht,hz,?_⟩
  rw [hr,hi,et,ez,← transform_i hf hc]
  ring

#print axioms shifted
#print axioms smooth
#print axioms transform_i
end
end BlueGmSmooth

