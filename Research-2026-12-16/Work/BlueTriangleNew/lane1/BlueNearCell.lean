import BlueNearGraph
import BlueEdgeTarget
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
open scoped Classical
abbrev Fr := ℕ × ℕ
def frs (q : ℕ) : Finset Fr :=
  ((range q).filter (fun a => a.Coprime q)).image (fun a => (q,a))
def waveC (N X h i : ℕ) (p : Fr) : ℂ :=
  if X < i then amp (trueCoeff N) h p * e (fareyFraction p*i) else 0

theorem clipped_cast (N X q h i : ℕ) (hq : 0 < q) (hx : 2*h ≤ X) :
    (clippedPacket N X q h i:ℂ) = ∑ p ∈ frs q, waveC N X h i p := by
  by_cases t : X < i
  · have hi : 2*h ≤ i := by omega
    have a : packet N q h i = ∑ d ∈ range h,
        (trueCoeff N q * ratSum q (i-d) - trueCoeff N q * ratSum q (i-h-d)) := by
      unfold packet numerator ratSum
      simp only [ite_mul,zero_mul]
      rw [← sum_filter]
      simp only [mul_sum, ← sum_sub_distrib]
      rw [sum_comm (s:=range h)]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_assoc,show (i:ℝ)*r/q = (r:ℝ)/q*i by ring,phasor _ h i hi,mul_sum]
      simp_rw [mul_sub]
    have c : packet N q h i = (clippedPacket N X q h i:ℂ) := by
      rw [a,signed_packet N X q h i hq hx,ite_eq_left t,signedPulse,mul_sum,Complex.ofReal_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [signed_atom N q _ hq,signed_atom N q _ hq,mul_sub,Complex.ofReal_sub]
    rw [← c,frs,sum_image (fun i _ j _ h => (Prod.mk.inj h).2),sum_filter]
    unfold packet
    refine sum_congr rfl fun r _ => ?_
    simp only [numerator,amp,waveC,fareyFraction,ite_eq_left t,ite_mul,zero_mul]
    rw [div_mul_eq_mul_div,mul_comm (r:ℝ)]
  · simp [clippedPacket,waveC,t]

def cell (N X M h : ℕ) (p r : Fr) : ℝ :=
  ∑ i ∈ range (M+1), (waveC N X h i p * waveC N X h (M-i) r).re

lemma cell_pack (N X M h q r : ℕ) (hq : 0 < q) (hr : 0 < r) (hx : 2*h ≤ X) :
    packCv N X M h q r = ∑ p ∈ frs q, ∑ t ∈ frs r, cell N X M h p t := by
  unfold packCv cv cell
  calc
    _ = ∑ i ∈ range (M+1), ∑ p ∈ frs q, ∑ t ∈ frs r,
          (waveC N X h i p * waveC N X h (M-i) t).re := by
      refine sum_congr rfl fun i _ => ?_
      simp only [← Complex.re_sum,← sum_mul_sum,← clipped_cast N X q h i hq hx,
        ← clipped_cast N X r h (M-i) hr hx,← Complex.ofReal_mul,Complex.ofReal_re]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => sum_comm)

lemma cell_bound (N X M h : ℕ) (p r : Fr) (hn : 2 ≤ N) (hm : M ≤ N) :
    |cell N X M h p r| ≤ (2*N:ℝ)*(A N h p * A N h r) := by
  have b (i : ℕ) (w : Fr) : ‖waveC N X h i w‖ ≤ A N h w := by
    unfold waveC A
    split
    · rw [norm_mul,norm_e,mul_one]
    · simp
  unfold cell
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (M+1), A N h p * A N h r := by
      refine sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul (b i p) (b _ r) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show M+1 ≤ 2*N by omega))
        (by unfold A; positivity)

def freq (N X M h : ℕ) (g : Fr → Fr → Prop) :=
  ∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, if g p r then cell N X M h p r else 0

theorem remove_local (N X M h : ℕ) (g : Fr → Fr → Prop) (hn : 2 ≤ N) (hm : M ≤ N) :
    |freq N X M h g - freq N X M h (fun p r => g p r ∧ ¬localEdge N p r)| ≤
      6860 * Real.exp 6 * N * h * Real.log N := by
  calc
    _ ≤ (2*N:ℝ)*(∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N,
         if localEdge N p r then A N h p * A N h r else 0) := by
      unfold freq
      rw [← sum_sub_distrib,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun p _ => ?_
      rw [← sum_sub_distrib,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun r _ => ?_
      by_cases y : localEdge N p r
      · by_cases z : g p r
        · simpa [y,z] using cell_bound N X M h p r hn hm
        · simp [y,z];unfold A;positivity
      · simp [y]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (nearGraph N h hn) (by positivity : 0 ≤ 2*(N:ℝ))).trans
      exact le_of_eq (by ring)
end
end BlueMobius
#print axioms BlueMobius.cell_pack
#print axioms BlueMobius.remove_local