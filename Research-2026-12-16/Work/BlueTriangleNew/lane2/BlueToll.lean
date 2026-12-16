import BlueOrbit
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def toll (p s i : ℕ) : ℝ := if s < i ∧ p ∣ i-s then p else 0

lemma toll_nonneg (p s i : ℕ) : 0 ≤ toll p s i := by unfold toll;split <;>positivity

lemma toll_mass (M p s : ℕ) (hp : 0 < p) :
    (∑ i ∈ range (M+1), toll p s i) ≤ M := by
  have sub : (range (M+1)).filter (fun i => s < i ∧ p ∣ i-s) ⊆
      (Icc 1 (M/p)).image (fun k => s+p*k) := by
    intro i hi
    obtain ⟨a,b,⟨k,hk⟩⟩ := mem_filter.mp hi
    have t := mem_range.mp a
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,by omega⟩
    · by_contra h
      rw [show k=0 by omega,mul_zero] at hk;omega
    · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];omega)
  unfold toll
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have z := (card_le_card sub).trans card_image_le
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at z
  exact_mod_cast (Nat.le_div_iff_mul_le hp).mp z

def collision (p s t M : ℕ) : ℝ :=
  if s+t<M ∧ p ∣ M-(s+t) then p else 0

lemma collision_nonneg (p s t M : ℕ) : 0 ≤ collision p s t M := by
  unfold collision;split <;>positivity

lemma toll_pair (M p s t : ℕ) (hp : 0 < p) (hm : 1 ≤ M) :
    (∑ i ∈ range (M+1), (1+toll p s i)*(1+toll p t (M-i))) ≤
      M*(4+collision p s t M) := by
  have e (i : ℕ) :
      (1+toll p s i)*(1+toll p t (M-i)) ≤
      1+toll p s i+toll p t (M-i)+toll p s i*collision p s t M := by
    have v : toll p s i*toll p t (M-i) ≤ toll p s i*collision p s t M := by
      by_cases a : s < i ∧ p ∣ i-s
      · by_cases b : t<M-i ∧ p ∣ M-i-t
        · have c : s+t<M ∧ p ∣ M-(s+t) := by
            refine ⟨by omega,?_⟩
            rw [show M-(s+t)=i-s+(M-i-t) by omega];exact dvd_add a.2 b.2
          simp [toll,collision,a,b,c]
        · rw [show toll p t (M-i)=0 by simp [toll,b],mul_zero]
          exact mul_nonneg (toll_nonneg _ _ _) (collision_nonneg _ _ _ _)
      · simp [toll,a]
    linarith
  apply (sum_le_sum (fun i _ => e i)).trans
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← sum_mul]
  have v := sum_range_reflect (toll p t) (M+1)
  simp only [Nat.add_sub_cancel] at v
  rw [v,Nat.cast_add,Nat.cast_one]
  linarith [toll_mass M p s hp,toll_mass M p t hp,show (1:ℝ) ≤ M by exact_mod_cast hm,
    mul_le_mul_of_nonneg_right (toll_mass M p s hp) (collision_nonneg p s t M)]

def puCost (N p u : ℕ) : ℝ := ‖trueCoeff N (p*u)‖*u
def pulseCost (p h i : ℕ) : ℝ := ∑ s ∈ range (2*h), (1+toll p s i)

lemma pulse_nonneg (p h i : ℕ) : 0 ≤ pulseCost p h i :=
  sum_nonneg fun s _ => add_nonneg zero_le_one (toll_nonneg _ _ _)

lemma rat_toll (N p u i s : ℕ) (hp : p.Prime) (hu : 0 < u) (hc : p.Coprime u)
    (hi : s < i) : ‖trueCoeff N (p*u) * ratSum (p*u) (i-s)‖ ≤ puCost N p u*(1+toll p s i) := by
  rw [norm_mul,puCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases a : p ∣ i-s
  · apply (rat_basic _ _).trans
    rw [toll,ite_eq_left ⟨hi,a⟩,Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α:=ℝ) u]
  · rw [prime_away _ _ _ hp hu hc a,norm_neg,toll,ite_eq_right (by tauto : ¬ (s < i ∧ p ∣ i-s)),
      add_zero,mul_one]
    exact rat_basic _ _

lemma packet_toll (N X p u h i : ℕ) (hp : p.Prime) (hu : 0 < u) (hc : p.Coprime u)
    (hx : 2*h ≤ X) :
    |clippedPacket N X (p*u) h i| ≤ puCost N p u * pulseCost p h i := by
  by_cases t : X < i
  · have hi : 2*h ≤ i := by omega
    let q := p*u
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
    rw [clippedPacket,ite_eq_left t]
    apply (Complex.abs_re_le_norm _).trans
    rw [a,pulseCost,two_mul,sum_range_add,← sum_add_distrib,mul_sum]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun d hd => ?_
    have := mem_range.mp hd
    rw [mul_add,Nat.sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add (rat_toll _ _ _ _ _ hp hu hc (by omega))
      (rat_toll _ _ _ _ _ hp hu hc (by omega)))
  · rw [clippedPacket,ite_eq_right t,abs_zero]
    exact mul_nonneg (by unfold puCost; positivity) (pulse_nonneg _ _ _)

def totalCollision (p h M : ℕ) : ℝ :=
  ∑ s ∈ range (2*h), ∑ t ∈ range (2*h), (4+collision p s t M)

lemma pulse_pair (M p h : ℕ) (hp : 0 < p) (hm : 1 ≤ M) :
    (∑ i ∈ range (M+1), pulseCost p h i * pulseCost p h (M-i)) ≤ M*totalCollision p h M := by
  unfold pulseCost totalCollision
  simp_rw [sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun t _ => toll_pair M p s t hp hm

end
end TriangleSpectrum
#print axioms TriangleSpectrum.packet_toll
#print axioms TriangleSpectrum.pulse_pair
