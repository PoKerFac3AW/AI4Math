import BlueGmBlock
import BlueRHMicro
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools BlueGmExact BlueGmZeta
namespace BlueGmReindex
noncomputable section
set_option maxHeartbeats 1000000

theorem reindex (Z : ZetaZeroEnumeration) (f a : ℂ → ℂ)
    (h : Summable (fun z => ‖a z‖))
    (hon : ∀ z ∈ CriticalStripZeros, a z = (analyticOrderNatAt riemannZeta z : ℂ)*f z)
    (hoff : ∀ z ∉ CriticalStripZeros, a z = 0) :
    Summable (fun n : ℕ => ‖f (Z.zero n)‖) ∧
    (∑' z : ℂ, a z) = ∑' n : ℕ, f (Z.zero n) := by
  classical
  let S := fun z : ℂ => Z.zero ⁻¹' ({z} : Set ℂ)
  have hf (z : ℂ) : (S z).Finite :=
    (Z.finite_norm_le ‖z‖).subset fun n hn => by
      change ‖Z.zero n‖ ≤ ‖z‖
      rw [show Z.zero n = z from hn]
  have hm (z : ℂ) : a z = ((S z).ncard:ℂ) * f z := by
    by_cases hz : z ∈ CriticalStripZeros
    · rw [hon z hz]
      change _ = (({n | Z.zero n = z}.ncard : ℕ):ℂ) * f z
      rw [Z.count_fiber z hz]
    · have he : S z = ∅ := Set.eq_empty_of_forall_notMem fun n hn =>
        hz ((show Z.zero n = z from hn) ▸ Z.mem_strip n)
      simp [hoff z hz,he]
  have he (z : ℂ) (n : S z) : Z.zero n = z := n.property
  have hc : Summable (fun n : ℕ => ‖f (Z.zero n)‖) := by
    apply (summable_partition (s := S) (fun n => norm_nonneg (f (Z.zero n)))
      (fun i => ⟨Z.zero i, rfl, fun j hj => (show Z.zero i = j from hj).symm⟩)).mpr
    constructor
    · intro z
      let :=  (hf z).fintype
      exact (hasSum_fintype _).summable
    · apply h.congr
      intro z
      let :=  (hf z).fintype
      simp_rw [he z]
      rw [hm z,norm_mul,Complex.norm_natCast,tsum_fintype,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Set.fintypeCard_eq_ncard]
  refine ⟨hc,?_⟩
  have hh := (Summable.of_norm hc).hasSum.tsum_fiberwise Z.zero
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro z
  change a z = (∑' n : S z, f (Z.zero n))
  let :=  (hf z).fintype
  simp_rw [he z]
  rw [hm z,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Set.fintypeCard_eq_ncard]

theorem critical (Z : ZetaZeroEnumeration) (X i h : ℕ) (hi : i < 2*X) (hh : h < i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    Summable (fun n : ℕ => ‖BlueGmExact.multiplier X i h u (Z.zero n)‖) ∧
    BlueGmBlock.critical X i h u = ∑' n : ℕ, BlueGmExact.multiplier X i h u (Z.zero n) := by
  apply reindex Z (multiplier X i h u) (term X i h u) (formula X i h hi hh u hu hu').2.1
  · intro z hz
    obtain ⟨a,b,c⟩ := mem_criticalStripZeros.mp hz
    simp [term,a,b,c]
  · intro z hz
    have hn : ¬ (0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :=
      fun ⟨a,b,c⟩ => hz (mem_criticalStripZeros.mpr ⟨c,a,b⟩)
    simp [term,hn]

#print axioms critical
end
end BlueGmReindex

