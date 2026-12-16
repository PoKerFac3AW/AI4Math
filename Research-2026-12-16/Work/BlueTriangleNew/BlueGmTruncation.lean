import BlueGmFinite
import BlueGmReindex
open GoldbachR581 BlueGmIntegrated BlueGmBlock BlueCellAccounting BlueLogEdges
open Finset MeasureTheory Filter AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open scoped Topology
namespace BlueGmTruncation
noncomputable section
set_option maxHeartbeats 1200000

def wave (X h : ℕ) (x : ℝ) (z : ℂ) :=
  (Complex.exp ((Real.log x : ℂ)*z) - Complex.exp ((Real.log (x-h) : ℂ)*z)) *
    Triangular.mellin (delta X) z / z

def packet (Z : ZetaZeroEnumeration) (s : Finset ℕ) (X h : ℕ) (x : ℝ) :=
  ∑ n ∈ s, wave X h x (Z.zero n)

lemma packet_cont (Z : ZetaZeroEnumeration) (s : Finset ℕ)
    (j h : ℕ) (hh : h < 2^j) :
    ContinuousOn (packet Z s (2^j) h) (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1))) := by
  unfold packet
  apply continuousOn_finsetSum
  intro n _ x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^j) hx.1
  have hx1 : x ≠ 0 := hx0.ne'
  have hx2 : x - (h:ℝ) ≠ 0 := by
    have : (h:ℝ) < (2:ℝ)^j := by exact_mod_cast hh
    linarith [hx.1]
  apply ContinuousAt.continuousWithinAt
  unfold wave
  fun_prop (disch := assumption)

lemma packet_lim (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : Tendsto s atTop atTop) (j h : ℕ) (hh : h < 2^j)
    (i : ℕ) (hi : i ∈ block j) (u : ℝ) (hu : u ∈ core) :
    Tendsto (fun n => packet Z (s n) (2^j) h (i+u)) atTop
      (𝓝 (critical (2^j) i h u)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  rw [pow_succ'] at hi₂
  have hhi := hh.trans_le hi₁
  obtain ⟨h₁,h₂⟩ := BlueGmReindex.critical Z _ _ h hi₂ hhi u hu.1 hu.2
  have he (z : ℂ) : wave (2^j) h ((i:ℝ)+u) z = BlueGmExact.multiplier (2^j) i h u z := by
    unfold wave BlueGmExact.multiplier
    rw [Nat.cast_sub hhi.le,show (i:ℝ)+u-h=(i:ℝ)-h+u by ring]
  unfold packet
  simp_rw [he,h₂]
  exact (show Tendsto (fun t : Finset ℕ => ∑ n ∈ t, BlueGmExact.multiplier (2^j) i h u (Z.zero n))
    atTop _ from (Summable.of_norm h₁).hasSum).comp hs

theorem transfer (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : Tendsto s atTop atTop) (j h : ℕ) (hh : h < 2^j)
    (C : ℝ) (hb : ∀ᶠ n in atTop,
      (∫ x in (2:ℝ)^j..(2:ℝ)^(j+1), ‖packet Z (s n) (2^j) h x‖^2) ≤ C) :
    B h j ≤ 56*(2:ℝ)^j + 4*C := by
  have hf := BlueGmFinite.pass j h hh (fun n => packet Z (s n) (2^j) h)
    (fun n => packet_cont Z (s n) j h hh) (packet_lim Z s hs j h hh) C hb
  have ha : IntegrableOn (fun _ => B h j) core := integrableOn_const measure_Icc_lt_top.ne
  have hd : IntegrableOn (fun _ => 56*(2:ℝ)^j) core := integrableOn_const measure_Icc_lt_top.ne
  have he : IntegrableOn (fun u => 2*spectral j h u) core :=
    ((cont_spectral j h hh).integrableOn_compact isCompact_Icc).const_mul 2
  have hp : (∫ _u in core, B h j) ≤ ∫ u in core, 56*(2:ℝ)^j+2*spectral j h u :=
    setIntegral_mono_on ha (hd.add he) measurableSet_Icc (fun u hu => (both j h hh u hu.1 hu.2).1)
  rw [integral_add hd he,integral_const_mul (2:ℝ),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)] at hp
  linarith

end
end BlueGmTruncation
#print axioms BlueGmTruncation.transfer
