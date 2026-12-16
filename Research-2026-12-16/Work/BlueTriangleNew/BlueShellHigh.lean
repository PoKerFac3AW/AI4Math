import BlueTailAdd
import BlueLiftBounds
open Finset MeasureTheory BlueTranslateL2 BlueLiftBounds BlueGmTruncation
open BlueExplicitMatrix BlueDyadicCubic MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueShellTail
noncomputable section
set_option maxHeartbeats 1300000

lemma packet_continuous (s : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) (hm : m < j) :
    ContinuousOn (wavePacket s γ j m) (Set.Icc ((2:ℝ)^j) (2*2^j)) := by
  unfold wavePacket
  apply continuousOn_finsetSum
  intro n _ x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^j) hx.1
  have hx1 : x ≠ 0 := hx0.ne'
  have hx2 : x - ((2^m:ℕ):ℝ) ≠ 0 := by
    have : (2:ℝ)^m < (2:ℝ)^j := pow_lt_pow_right₀ (by norm_num) hm
    push_cast
    linarith [hx.1]
  apply ContinuousAt.continuousWithinAt
  unfold wave
  fun_prop (disch := assumption)

lemma high_price (j d : ℕ) (A K C w c : ℝ)
    (hA : 0 < A) (hk : 0 < K) (hc : 0 < C)
    (hw : w / 2^(j+1+d) ≤ K*(((j+1+d:ℕ):ℝ)+1)^2)
    (hs : c ≤ C*2^(j+1+d)) :
    A * (((2:ℝ)^j)^2 / ((2:ℝ)^(j+1+d))^2 * (w+c)) ≤
      A*(K+C)*2^j * (1/2:ℝ)^d * ((j:ℝ)+2+d)^2 := by
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^(j+1+d))] at hw
  have hn : C * 2^(j+1+d) ≤ C*(((j+1+d:ℕ):ℝ)+1)^2*2^(j+1+d) := by
    gcongr
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp;positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hw (hs.trans hn))
    (by positivity : 0 ≤ ((2:ℝ)^j)^2 / ((2:ℝ)^(j+1+d))^2)) hA.le).trans ?_
  push_cast
  rw [pow_add,pow_succ]
  rw [show (j:ℝ)+1+d+1 = (j:ℝ)+2+d by ring,div_pow,one_pow]
  field_simp
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)

theorem high (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (A : ℝ) (ha : 0 < A)
    (hp : ∀ j m t : ℕ, m < j →
      energy (wavePacket (s t) (fun i => (Z.zero i).im) j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      A * (((2:ℝ)^j)^2 / ((2:ℝ)^t)^2 * (W (s t) (fun i => (Z.zero i).im) j +
        (((s t).card:ℝ) / (2:ℝ)^t)^2))) :
    ∃ U : ℝ, 0 < U ∧ ∀ j m M : ℕ, m < j →
      energy (fun x => ∑ d ∈ range M, wavePacket (s (j+1+d)) (fun i => (Z.zero i).im) j m x)
        ((2:ℝ)^j) (2*(2:ℝ)^j) ≤ U * 2^j * ((j:ℝ)+1)^2 := by
  obtain ⟨K,hk,hw⟩ := BlueLorentz.low_all hRH Z s hs
  obtain ⟨C,hc,hc'⟩ := cards hRH Z s hs
  refine ⟨264*(A*(K+C)),by positivity,?_⟩
  intro j m M hm
  rw [mul_assoc 264]
  apply tail_add j M _ _ _ (fun _ => packet_continuous _ _ j m hm) _ (by positivity)
  intro d
  exact (hp j m (j+1+d) hm).trans (high_price j d A K C _ _ ha hk hc
    (hw (j+1+d) j) (hc' (j+1+d)))

#print axioms high
end
end BlueShellTail
