import BlueRHBase
open Finset
namespace GoldbachShortInterval
noncomputable section
open scoped Classical

/-- Exact unit bin (t,t+1], retaining the top endpoint. -/
def criticalUnitBin (t : ℝ) : Finset ℂ :=
  (smoothedZeroCut t (t+2)).filter (fun z => z.im ≤ t + 1)

theorem mem_criticalUnitBin {t : ℝ} {z : ℂ} :
    z ∈ criticalUnitBin t ↔ z.re=1/2 ∧ t<z.im ∧ z.im≤t+1 ∧ riemannZeta z=0 := by
  rw [criticalUnitBin, mem_filter, mem_smoothedZeroCut]
  constructor
  · rintro ⟨⟨ha,hb,_,hc⟩,hd⟩; exact ⟨ha,hb,hd,hc⟩
  · rintro ⟨ha,hb,hd,hc⟩; exact ⟨⟨ha,hb,by linarith,hc⟩,hd⟩

theorem critical_unit_copies (hRH : RiemannHypothesis) (t : ℝ) :
    ((zetaZeroCopies (criticalUnitBin t)).card : ℝ) ≤ 55 * Real.log (2 + |t|) := by
  let S := criticalUnitBin t
  have hs (z : ℂ) (hz : z ∈ S) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
    obtain ⟨e,_,_,g⟩ := mem_criticalUnitBin.mp hz
    exact ⟨by linarith,by linarith,g⟩
  have lo : 2 ≤ 2+|t| := by linarith [abs_nonneg t]
  have hu : (10:ℝ)^13 ≤ (2+|t|)^44 := by
    exact le_trans (by norm_num : (10:ℝ)^13 ≤ 2^44) (pow_le_pow_left₀ (by norm_num) lo _)
  have ht : |t| ≤ (2+|t|)^44 := by
    exact le_trans (by linarith : |t| ≤ 2+|t|) (le_self_pow₀ (by linarith) (by norm_num))
  have row := riemannZeta_copies_poisson_row hRH S hs hu ht
  rw [Real.log_pow] at row
  have bound : (∑ _i ∈ zetaZeroCopies S, (4:ℝ)/5) ≤
      ∑ i ∈ zetaZeroCopies S, 4/(4+(t-i.1.im)^2) := by
    refine sum_le_sum fun i hi => ?_
    have hz : i.1 ∈ S := (mem_sigma.mp hi).1
    obtain ⟨_,h₁,h₂,_⟩ := mem_criticalUnitBin.mp hz
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  rw [sum_const, nsmul_eq_mul] at bound
  norm_num at row
  change ((zetaZeroCopies S).card : ℝ) ≤ _
  linarith

#print axioms mem_criticalUnitBin
#print axioms critical_unit_copies
end
end GoldbachShortInterval