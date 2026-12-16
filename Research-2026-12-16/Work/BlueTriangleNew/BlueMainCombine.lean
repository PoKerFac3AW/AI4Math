import BlueMainCost
import BlueTrueTail
open Finset MeasureTheory BlueTranslateL2 BlueShellTail
open BlueLiftBounds BlueDyadicCubic BlueGmTruncation
namespace BlueMainBlock
noncomputable section
set_option maxHeartbeats 1400000

lemma sq_add (a b : ℂ) : ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]

lemma sq_three (a b c : ℂ) :
    ‖a+(b+c)+star (b+c)‖^2 ≤ 4*‖a‖^2 + 12*‖b‖^2 + 12*‖c‖^2 := by
  have h := sq_add (a+(b+c)) (star (b+c))
  rw [norm_star] at h
  linarith only [h, sq_add a (b+c), sq_add b c]

lemma join (A F G : ℝ → ℂ) (a b : ℝ) (ha : ContinuousOn A (Set.Icc a b))
    (hf : ContinuousOn F (Set.Icc a b)) (hg : ContinuousOn G (Set.Icc a b)) :
    energy (fun x => A x+(F x+G x)+star (F x+G x)) a b ≤
      4*energy A a b + 12*energy F a b + 12*energy G a b := by
  have hp : ContinuousOn (fun x => A x+(F x+G x)+star (F x+G x)) (Set.Icc a b) :=
    (ha.add (hf.add hg)).add ((hf.add hg).star)
  have hi := ((ha.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc).const_mul (4:ℝ)
  have hj := ((hf.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc).const_mul (12:ℝ)
  have hk := ((hg.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc).const_mul (12:ℝ)
  unfold energy
  erw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi hj,
    ← integral_add (hi.add hj) hk]
  exact integral_mono ((hp.norm.pow 2).integrableOn_compact isCompact_Icc) ((hi.add hj).add hk)
    (fun x => sq_three (A x) (F x) (G x))

def whole (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (lo : Finset ℕ) (j m M : ℕ) (x : ℝ) :=
    wavePacket lo γ j m x + block s γ j m M x + star (block s γ j m M x)

lemma combine (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (lo : Finset ℕ) (j m M : ℕ) (hm : m < j) :
    energy (whole s γ lo j m (j+1+M)) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      4*energy (wavePacket lo γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j)
      + 12*energy (block s γ j m (j+1)) ((2:ℝ)^j) (2*(2:ℝ)^j)
      + 12*energy (fun x => ∑ d ∈ range M, wavePacket (s (j+1+d)) γ j m x)
         ((2:ℝ)^j) (2*(2:ℝ)^j) := by
  let G := fun x => ∑ d ∈ range M, wavePacket (s (j+1+d)) γ j m x
  have he : whole s γ lo j m (j+1+M) =
      fun x => wavePacket lo γ j m x + (block s γ j m (j+1) x + G x) +
        star (block s γ j m (j+1) x + G x) := by
    funext x
    unfold whole block G
    rw [sum_range_add]
  rw [he]
  apply join _ _ G _ _ (packet_continuous _ _ _ _ hm)
  · exact continuousOn_finsetSum _ (fun n _ => packet_continuous _ _ _ _ hm)
  · exact continuousOn_finsetSum _ (fun n _ => packet_continuous _ _ _ _ hm)
end
end BlueMainBlock
#print axioms BlueMainBlock.combine
