import BlueEndpoint
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def narrowed (N X M h P Q T U : ℕ) :=
  ∑ q ∈ Ioc P U, ∑ r ∈ Ioc P U,
    if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0

lemma edge_difference (N X M h P Q T U : ℕ) (hu : U ≤ N) (hq : Q ≤ U) (ht : T ≤ U) :
    survivor N X M h P Q T - narrowed N X M h P Q T U =
    cv (packSum N X h (Ioc P N)) (packSum N X h (Ioc P N)) M -
    cv (packSum N X h (Ioc P U)) (packSum N X h (Ioc P U)) M -
    upperDiag N X M h P U := by
  let err := fun q r => packCv N X M h q r -
    (if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0)
  have ex (q r : ℕ) (ha : 0 < q) (hb : 0 < r) (hc : U < max q r) :
      err q r = if r = q then packCv N X M h q q else 0 := by
    by_cases d : r = q
    · subst r; simp [err]
    have z : max q r ≤ q*r := max_le (Nat.le_mul_of_pos_right q hb) (Nat.le_mul_of_pos_left r ha)
    have ok : q ≠ r ∧ Q < max q r ∧ T < q*r := by omega
    simp only [err,ite_eq_left ok,ite_eq_right d,sub_self]
  have sub : Ioc P U ⊆ Ioc P N := Ioc_subset_Ioc le_rfl hu
  have rows (q : ℕ) (ha : q ∈ Ioc P N) :
      (∑ r ∈ Ioc P N, err q r) =
      (if q ≤ U then ∑ r ∈ Ioc P U, err q r else 0) +
        if U < q then packCv N X M h q q else 0 := by
    have a := mem_Ioc.mp ha
    by_cases d : q ≤ U
    · rw [ite_eq_left d,ite_eq_right (not_lt.mpr d),add_zero]
      symm
      refine sum_subset sub fun r hr he => ?_
      have b := mem_Ioc.mp hr
      simp only [mem_Ioc] at he
      rw [ex q r (by omega) (by omega) (by omega),ite_eq_right (by omega)]
    · rw [ite_eq_right d,ite_eq_left (by omega : U < q),zero_add]
      trans ∑ r ∈ Ioc P N, if r = q then packCv N X M h q q else 0
      · refine sum_congr rfl fun r hr => ?_
        have b := mem_Ioc.mp hr
        exact ex q r (by omega) (by omega) (by omega)
      · simp [ha]
  have b := sum_congr (s₁:=Ioc P N) rfl rows
  rw [sum_add_distrib,← sum_filter,show (Ioc P N).filter (· ≤ U) = Ioc P U by ext; simp;omega] at b
  unfold err at b
  simp_rw [sum_sub_distrib] at b
  rw [pack_cv_expansion,pack_cv_expansion]
  unfold survivor narrowed upperDiag
  linarith

lemma tail_power (N X h P M : ℕ) (C : ℝ) (hn : 3 ≤ N) (hp : 1 ≤ P) (hph : P ≤ h)
    (hh : h ≤ N) (hs : P^3 ≤ N*h) (hx : 2*h+1 ≤ X) (hm : M ≤ N)
    (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (packSum N X h (Ioc P N)) M ≤
     (256*C + 784*Real.exp 6)*(1+Real.log N)^2*N*h := by
  have hu : 1 ≤ 1+Real.log N := by linarith [log_lower N (by omega)]
  have hpn : P ≤ N := by omega
  have pb := model_power N X h P (trueCoeff N) (49 * Real.exp 6) (by positivity)
      ⟨hp,hph,hs,prefix_spectrum N P hpn⟩
  have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
  rw [min_eq_left hh] at j
  have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
  apply (power_mono _ hm).trans
  calc
    _ ≤ 2*power2 (rawClipped X h) N + 2*power2 (cut X P h (trueCoeff N)) N := by
      unfold power2
      rw [pack_mid N X h P N hpn,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have y : rawClipped X h i = cut X N h (trueCoeff N) i := by
        rw [raw_exact_packets N X h i (by omega) hx (Nat.le_of_lt_succ (mem_range.mp hi)),prefix_sum]
      rw [y]
      nlinarith [sq_nonneg (cut X N h (trueCoeff N) i + cut X P h (trueCoeff N) i)]
    _ ≤ _ := by
      linarith [haar_step N X h,mul_le_mul_of_nonneg_right (one_le_pow₀ hu (n:=2))
        (by positivity : 0 ≤ Real.exp 6 * N * h)]

end
end BlueMobius
#print axioms BlueMobius.edge_difference
#print axioms BlueMobius.tail_power