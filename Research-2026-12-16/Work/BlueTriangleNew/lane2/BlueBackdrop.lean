import BlueRampRH
open Finset TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def upperSet (N m : ℕ) := bigP N (N/m+1)
def rough (N m : ℕ) := (Icc 1 N).filter (fun q => ∃ p ∈ upperSet N m, p ∣ q)
def backdrop (N X h m i : ℕ) :=
  ∑ p ∈ upperSet N m, baseCut N X p h i

lemma upper_card (N m : ℕ) : (upperSet N m).card ≤ N := by
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card
    (show upperSet N m ⊆ Icc 1 N from filter_subset _ _)

lemma group_power (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    power2 (fun i => ∑ p ∈ S, f p i) N ≤ S.card*∑ p ∈ S, power2 (f p) N := by
  unfold power2
  rw [sum_comm (s:=S),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => f p i)
  simpa using e

lemma baseCost (N X h m p : ℕ) (hm : 2 ≤ m) (hs : N < (N/m+1)^2) (hp : p ∈ upperSet N m) :
    power2 (baseCut N X p h) N ≤ 784 * Real.exp 6 * N * h * m^4 / (N:ℝ)^2 := by
  obtain ⟨u,v,w⟩ := mem_filter.mp hp
  have hp0 := v.pos
  have hpn := (mem_Icc.mp u).2
  have hnp := hs.trans_le (Nat.pow_le_pow_left w 2)
  have t := (Nat.le_div_iff_mul_le hp0).mpr (show 1*p ≤ N by omega)
  have p2 : (N/p)^2 ≤ N := by
    have e := Nat.div_mul_le_self N p
    have d : N/p ≤ p := by
      rw [sq] at hnp
      by_contra! bad
      have := Nat.mul_lt_mul_of_pos_right bad hp0
      omega
    rw [sq];exact (Nat.mul_le_mul_left _ d).trans e
  let U := ∑ q ∈ Icc 1 (N/p), puCost N p q
  have m1 : residueMass (N/p) h (back N p) ≤ 2*h*U^2 := by
    have a : (∑ q ∈ Icc 1 (N/p), puCost N p q^2) ≤ U^2 := by
      unfold U
      rw [sq,sum_mul_sum]
      refine sum_le_sum fun q hq => ?_
      rw [sq]
      exact single_le_sum (f:=fun r => puCost N p q * puCost N p r)
        (fun _ _ => by unfold puCost; positivity) hq
    apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ)≤2*h))
    unfold residueMass
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have z : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
      exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
    have q2 : (q:ℝ) ≤ (q:ℝ)^2 := by
      exact_mod_cast (show q ≤ q^2 by nlinarith [(mem_Icc.mp hq).1])
    unfold back puCost
    rw [mul_pow, show 2*(h:ℝ)*(‖trueCoeff N (p*q)‖^2*q^2) =
        ‖trueCoeff N (p*q)‖^2*(2*q^2*h) by ring]
    gcongr
  have z : (N:ℝ) ≤ p*m := by
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N (by omega : 0 < m)).le.trans (Nat.mul_le_mul_left m w)
  have hN : (0:ℝ) < N := by exact_mod_cast (hp0.trans_le hpn)
  have y : U^2*(N:ℝ)^2 ≤ 196*Real.exp 6*m^4 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)^2)
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le z 4) (sq_nonneg U)
    have b := mul_le_mul_of_nonneg_right (pu_energy N p v hnp) (show 0 ≤ (m:ℝ)^4 by positivity)
    unfold U at *
    linarith
  have q2 : (↑(N/p:ℕ):ℝ)^2 ≤ N := by exact_mod_cast p2
  apply (large_cut_sharp N X (N/p) h (back N p) t).trans
  apply (mul_le_mul (show (N:ℝ)+(↑(N/p:ℕ):ℝ)^2 ≤ 2*N by linarith) m1
    (by unfold residueMass; positivity) (by positivity)).trans
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left y (show 0 ≤ 4*(N:ℝ)*h by positivity)]

theorem backdrop_power (N X h m : ℕ) (hn : 1 ≤ N) (hm : 2 ≤ m) (hs : N < (N/m+1)^2) :
    power2 (backdrop N X h m) N ≤ 784*Real.exp 6*N*h*m^4 := by
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  apply (group_power N (upperSet N m) (fun p => baseCut N X p h)).trans
  have z := sum_le_sum (s:=upperSet N m) (fun p u => baseCost N X h m p hm hs u)
  rw [sum_const,nsmul_eq_mul] at z
  apply (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans
  have c : ((upperSet N m).card:ℝ) ≤ N := by exact_mod_cast upper_card N m
  rw [← mul_assoc,← sq,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ 784*Real.exp 6*N*h*m^4 by positivity)).trans (le_of_eq (by ring))

end
end TriangleSpectrum
#print axioms TriangleSpectrum.backdrop_power
