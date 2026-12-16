import BlueEndpoint
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
open scoped ArithmeticFunction.Moebius
namespace BlueMobius
noncomputable section

lemma ramanujan_inversion (q n : ℕ) (hq : 0 < q) :
    ratSum q n = ∑ x ∈ q.divisorsAntidiagonal,
      (μ x.1:ℂ) * (if x.2 ∣ n then (x.2:ℂ) else 0) := by
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:= fun d => ratSum d n) (g:= fun d => if d ∣ n then (d:ℂ) else 0)).mp
    (fun d hd => rat_orth d n hd) q hq).symm

def ramSigned (q n : ℕ) : ℝ :=
  ∑ x ∈ q.divisorsAntidiagonal, (μ x.2:ℝ) * (if x.2 ∣ n then (x.2:ℝ) else 0)

lemma ramanujan_signed (q n : ℕ) (hs : Squarefree q) :
    (μ q:ℂ) * ratSum q n = (ramSigned q n:ℂ) := by
  have hq := Nat.pos_of_ne_zero hs.ne_zero
  rw [ramanujan_inversion q n hq,mul_sum,ramSigned,Complex.ofReal_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have cp : x.1.Coprime x.2 := Nat.coprime_of_squarefree_mul (by rw [he]; exact hs)
  have ha := ArithmeticFunction.moebius_sq_eq_one_of_squarefree
    (hs.squarefree_of_dvd (show x.1 ∣ q from ⟨x.2,he.symm⟩))
  have b := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cp
  rw [he] at b
  have z : μ q * μ x.1 = μ x.2 := by
    rw [b,mul_right_comm,← sq,ha,one_mul]
  rw [← mul_assoc,← Int.cast_mul,z]
  split <;> simp [*]

def signedAmp (N q : ℕ) : ℝ :=
  if Squarefree q then ffSum q.primeFactors (N/q) ((N:ℝ)/q) / q else 0

lemma signed_atom (N q n : ℕ) (hq : 0 < q) :
    trueCoeff N q * ratSum q n = ((signedAmp N q * ramSigned q n:ℝ):ℂ) := by
  rw [trueCoeff,coeff_formula N q hq,signedAmp]
  split
  · rename_i hs
    simp only [Complex.ofReal_mul,← ramanujan_signed q n hs]
    push_cast;ring
  · rename_i hs
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

def signedPulse (q h i : ℕ) := ∑ d ∈ range h, (ramSigned q (i-d) - ramSigned q (i-h-d))

lemma signed_packet (N X q h i : ℕ) (hq : 0 < q) (hx : 2*h ≤ X) :
    clippedPacket N X q h i = if X < i then signedAmp N q * signedPulse q h i else 0 := by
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
    rw [clippedPacket,ite_eq_left t,ite_eq_left t,a,Complex.re_sum,signedPulse,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [signed_atom N q _ hq,signed_atom N q _ hq,Complex.sub_re,Complex.ofReal_re,
        Complex.ofReal_re,mul_sub]
  · simp [clippedPacket,t]

end
end BlueMobius
#print axioms BlueMobius.signed_packet