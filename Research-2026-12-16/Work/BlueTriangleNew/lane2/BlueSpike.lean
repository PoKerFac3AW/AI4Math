import BlueMultiple
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
namespace TriangleSpectrum
noncomputable section

lemma prime_scale_weight (N p u : ℕ) (hp : p.Prime) (hs : N < p^2)
    (hu : u ∈ Icc 1 (N/p)) :
    selbergW N (p*u) = -((μ u:ℝ)*Real.log (((N:ℝ)/p)/u)) := by
  have c := ps_coprime _ _ _ hp hs hu
  rw [selbergW,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime c,
    ArithmeticFunction.moebius_apply_prime hp,Int.cast_mul,Int.cast_neg,Int.cast_one,
    Nat.cast_mul,div_div]
  ring_nf

lemma spike_mul (N p k : ℕ) (hp : p.Prime) (hs : N < p^2)
    (hk : 1 ≤ k) (hk' : p*k ≤ N) :
    approxW N (coeff N (subw N p)) (p*k) = -spike N p (p*k) := by
  have hp' := hp.pos
  have hkN := (Nat.le_div_iff_mul_le hp').mpr (show k*p ≤ N by rwa [Nat.mul_comm])
  rw [divisor_model,sum_filter]
  have eq (d : ℕ) : (if d ∣ p*k then subw N p d else 0) =
      if p ∣ d then (if d ∣ p*k then selbergW N d else 0) else 0 := by
    unfold subw
    split_ifs <;> rfl
  simp_rw [eq]
  rw [← sum_filter,← mult_index _ _ hp' (fun d => if d ∣ p*k then selbergW N d else 0),
      spike,ite_eq_left (dvd_mul_right p k),Nat.mul_div_cancel_left _ hp']
  simp_rw [mul_dvd_mul_iff_left hp'.ne']
  rw [← sum_filter,show (Icc 1 (N/p)).filter (fun d => d ∣ k) = k.divisors by
    rw [truncated_filter _ _ (by omega)]
    exact filter_true_of_mem (fun d hd => (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)).trans hkN)]
  have he : ∀ u ∈ k.divisors, selbergW N (p*u) = -((μ u:ℝ)*Real.log (((N:ℝ)/p)/u)) :=
    fun u hu => prime_scale_weight _ _ _ hp hs (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu,
      (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hu)).trans hkN⟩)
  rw [sum_congr rfl he,sum_neg_distrib]
  by_cases t : k=1
  · subst k; simp
  rw [ite_eq_right t]
  have hz : (∑ d ∈ k.divisors, (μ d:ℝ)) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    simp [t]
  congr 1
  calc
    _ = ∑ d ∈ k.divisors, ((μ d:ℝ)*Real.log ((N:ℝ)/p) - (μ d:ℝ)*ArithmeticFunction.log d) := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      have hn := Nat.mul_pos hp' hk
      have : 0 < N := hn.trans_le hk'
      rw [Real.log_div (by positivity) (by positivity),mul_sub,ArithmeticFunction.log_apply]
    _ = _ := by
      rw [sum_sub_distrib,← sum_mul,hz,zero_mul,ArithmeticFunction.sum_moebius_mul_log_eq]
      ring

lemma spike_eq (N p n : ℕ) (hp : p.Prime) (hs : N < p^2)
    (hn : 1 ≤ n) (hn' : n ≤ N) :
    approxW N (coeff N (subw N p)) n = -spike N p n := by
  by_cases t : p ∣ n
  · obtain ⟨k,rfl⟩ := t
    exact spike_mul _ _ _ hp hs (Nat.pos_of_mul_pos_left hn) hn'
  rw [divisor_model,spike,ite_eq_right t,neg_zero]
  refine sum_eq_zero fun d hd => ?_
  exact ite_eq_right (fun e => t (dvd_trans e (mem_filter.mp hd).2))

lemma packet_atom (N X q h i : ℕ) (hx : 2*h ≤ X) (hi : X < i) :
    clippedPacket N X q h i = ∑ d ∈ range h, (atom N q (i-d) - atom N q (i-h-d)) := by
  have h2 : 2*h ≤ i := by omega
  have a : packet N q h i = ∑ d ∈ range h,
      (trueCoeff N q * ratSum q (i-d) - trueCoeff N q * ratSum q (i-h-d)) := by
    unfold packet numerator ratSum
    simp only [ite_mul,zero_mul]
    rw [← sum_filter]
    simp only [mul_sum, ← sum_sub_distrib]
    rw [sum_comm (s:=range h)]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_assoc,show (i:ℝ)*r/q = (r:ℝ)/q*i by ring,phasor _ h i h2,mul_sum]
    simp_rw [mul_sub]
  rw [clippedPacket,ite_eq_left hi,a,Complex.re_sum]
  simp only [Complex.sub_re,atom]

def peak (N X p h i : ℕ) := if X < i then haar (spike N p) h i else 0
def baseCut (N X p h : ℕ) := cut X (N/p) h (back N p)

theorem grouped_packets (N X p h i : ℕ) (hp : p.Prime) (hs : N < p^2)
    (hx : 2*h ≤ X) (hi : i ≤ N) :
    packSum N X h (multset N p) i = -peak N X p h i - baseCut N X p h i := by
  by_cases t : X < i
  · unfold packSum peak baseCut cut
    simp only [packet_atom _ _ _ _ _ hx t,ite_eq_left t]
    rw [sum_comm,haar,box_offsets _ _ _ (by omega),box_offsets _ _ _ (by omega),
        model_window _ _ _ _ (by omega),← sum_sub_distrib,← sum_neg_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_sub_distrib]
    have dh := mem_range.mp hd
    have v (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ N) := (split_approx N p n hp hs).symm.trans
      (spike_eq N p n hp hs hn hn')
    linarith [v (i-d) (by omega) (by omega), v (i-h-d) (by omega) (by omega)]
  · simp [packSum,clippedPacket,peak,baseCut,cut,t]

theorem mult_le (N G : ℕ) (hg : N < G^2) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    (∑ p ∈ bigP N G, ∑ q ∈ multset N p, f q) ≤ ∑ q ∈ Icc 1 N, f q := by
  unfold multset
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  by_cases t : ∃ p ∈ bigP N G, p ∣ q
  · obtain ⟨p,hp,d⟩ := t
    rw [sum_eq_single_of_mem p hp]
    · rw [ite_eq_left d]
    · intro r hr he
      exact ite_eq_right fun e => he (big_unique N G q r p hg (mem_Icc.mp hq).1
        (mem_Icc.mp hq).2 hr hp e d)
  · rw [sum_eq_zero (fun p hp => ite_eq_right fun e => t ⟨p,hp,e⟩)]
    exact hf q

def limb (N p : ℕ) := ∑ q ∈ multset N p, (q:ℝ)*‖trueCoeff N q‖^2

lemma base_energy (N X h p : ℕ) (hp : p.Prime) (hs : N < p^2) (hpN : p ≤ N) :
    power2 (baseCut N X p h) N ≤ 4*N*h*limb N p := by
  have hp0 := hp.pos
  have ha : 1 ≤ N/p := (Nat.le_div_iff_mul_le hp0).mpr (by simpa)
  have b : (N/p)^2 ≤ N := by
    have t := Nat.div_mul_le_self N p
    have u : N/p ≤ p := by
      by_contra! z
      rw [sq] at hs
      have w := Nat.mul_lt_mul_of_pos_right z hp0
      omega
    rw [sq]; exact (Nat.mul_le_mul_left _ u).trans t
  have e : residueMass (N/p) h (back N p) ≤ 2*h*limb N p := by
    unfold residueMass limb multset
    rw [← mult_index N p hp0 (fun q => (q:ℝ)*‖trueCoeff N q‖^2),mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hm : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
      exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
    have v : (q:ℝ) ≤ (↑(p*q:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q hp0
    rw [show 2*(h:ℝ)*(↑(p*q:ℕ)*‖trueCoeff N (p*q)‖^2) =
      ‖trueCoeff N (p*q)‖^2*(2*↑(p*q:ℕ)*h) by ring]
    unfold back
    gcongr
  apply (large_cut_sharp N X (N/p) h (back N p) ha).trans
  have hn : (↑(N/p:ℕ):ℝ)^2 ≤ N := by exact_mod_cast b
  have w := mul_le_mul (show (N:ℝ)+(↑(N/p:ℕ):ℝ)^2 ≤ 2*N by linarith) e
    (by unfold residueMass; positivity) (by positivity)
  linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.base_energy
#print axioms TriangleSpectrum.grouped_packets
