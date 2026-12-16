import BlueShellHigh
import BluePacketShell
open Finset MeasureTheory BlueTranslateL2 BlueLiftBounds
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueShellTail
noncomputable section

theorem true_tail (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ U : ℝ, 0 < U ∧ ∀ j m M : ℕ, m < j →
      energy (fun x => ∑ d ∈ range M, wavePacket (s (j+1+d)) (fun i => (Z.zero i).im) j m x)
        ((2:ℝ)^j) (2*(2:ℝ)^j) ≤ U * 2^j * ((j:ℝ)+1)^2 := by
  obtain ⟨A,ha,hp⟩ := BluePacketShell.bound
  apply high hRH Z s hs A ha
  intro j m t hm
  exact (hp j m t hm (s t) (fun i => (Z.zero i).im) (fun n hn =>
    (hs t n hn).1.trans (le_abs_self _))).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)

#print axioms true_tail
end
end BlueShellTail
