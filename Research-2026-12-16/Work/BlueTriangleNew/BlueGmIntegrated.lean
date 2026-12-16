import BlueGmShort
open Finset BlueGmBlock BlueGmRemainder BlueGmZeta BlueGmExact BlueLogEdges
open BlueGmShort BlueShortBudget BlueExactWindow MeasureTheory
namespace BlueGmIntegrated
noncomputable section
set_option maxHeartbeats 1100000
abbrev core := Set.Icc (1/4:ℝ) (3/4)

lemma cont_triv (X i h n : ℕ) :
    ContinuousOn (fun u => triv X i h u n) core := by
  intro u hu
  have h1 : (i:ℝ)+u ≠ 0 := by linarith [hu.1,Nat.cast_nonneg (α := ℝ) i]
  have h2 : ((i-h:ℕ):ℝ)+u ≠ 0 := by linarith [hu.1,Nat.cast_nonneg (α := ℝ) (i-h)]
  apply ContinuousAt.continuousWithinAt
  unfold triv multiplier
  fun_prop (disch := assumption)

lemma cont_critical (X i h : ℕ) (hi : i < 2*X) (hh : h < i) :
    ContinuousOn (critical X i h) core := by
  have ht : ContinuousOn (fun u => ∑' n : ℕ, triv X i h u n) core :=
    continuousOn_tsum (f := fun n u => triv X i h u n) (cont_triv X i h)
      (Real.summable_exp_nat_mul_iff.mpr (by norm_num : -(1:ℝ)/4 < 0))
      (fun n u hu => triv_cost X i h hi hh u hu.1 n)
  let A := (h:ℂ) * (GoldbachR581.Triangular.mellin (delta X) 1-1)
  let b := ((err (i:ℝ)-err ((i-h:ℕ):ℝ) : ℝ) : ℂ)
  have hc : ContinuousOn (fun u => A - (∑' n : ℕ, triv X i h u n) - b) core :=
    (continuousOn_const.sub ht).sub continuousOn_const
  apply hc.congr
  intro u hu
  have hf := (formula X i h hi hh u hu.1 hu.2).2.2
  change critical X i h u = A - (∑' n : ℕ, triv X i h u n) - b
  unfold b
  rw [hf]
  unfold critical A
  abel

lemma cont_spectral (j h : ℕ) (hh : h < 2^j) :
    ContinuousOn (spectral j h) core := by
  unfold spectral
  apply continuousOn_finsetSum
  intro i hi
  have hi' := (mem_Ico.mp hi).2
  rw [pow_succ'] at hi'
  exact (cont_critical _ i h hi' (hh.trans_le (mem_Ico.mp hi).1)).norm.pow 2

lemma cont_S (j : ℕ) : ContinuousOn (S j) core := by
  unfold S
  apply continuousOn_finsetSum
  intro m hm
  exact ((cont_spectral j (2^m)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hm))).div_const _).div_const _

def mean (j : ℕ) := 2 * ∫ u in core, S j u

lemma average_bound (a : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f core)
    (h : ∀ u ∈ core, a ≤ 112+2*f u) :
    a ≤ 112+2*(2*∫ u in core, f u) := by
  have hi : IntegrableOn f core := hf.integrableOn_compact isCompact_Icc
  have ha : IntegrableOn (fun _ => a) core := integrableOn_const measure_Icc_lt_top.ne
  have hb : IntegrableOn (fun _ => (112:ℝ)) core := integrableOn_const measure_Icc_lt_top.ne
  have hc : IntegrableOn (fun u => 2*f u) core := hi.const_mul 2
  have hp : (∫ _u in core, a) ≤ ∫ u in core, 112+2*f u :=
    setIntegral_mono_on ha (hb.add hc) measurableSet_Icc h
  rw [integral_add hb hc,
    integral_const_mul,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)] at hp
  linarith

theorem sharp_average (j : ℕ) : short j ≤ 112+2*mean j :=
  average_bound (short j) (S j) (cont_S j) (fun u hu => (equivalent j u hu.1 hu.2).1)

end
end BlueGmIntegrated
#print axioms BlueGmIntegrated.sharp_average
