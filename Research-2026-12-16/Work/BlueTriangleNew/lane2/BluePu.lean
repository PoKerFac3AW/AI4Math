import BlueToll
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

lemma ps_coprime (N p u : ℕ) (hp : p.Prime) (hs : N < p^2) (hu : u ∈ Icc 1 (N/p)) :
    p.Coprime u := by
  obtain ⟨a,b⟩ := mem_Icc.mp hu
  rw [hp.coprime_iff_not_dvd]
  intro d
  have w := Nat.mul_le_mul_right p (Nat.le_of_dvd a d)
  rw [sq] at hs
  have k := (Nat.le_div_iff_mul_le hp.pos).mp b
  omega

lemma pu_square (N p u : ℕ) (hp : p.Prime) (hs : N < p^2) (hu : u ∈ Icc 1 (N/p)) :
    (p*puCost N p u)^2 ≤ 196*env (primesTo (N/p)) u := by
  have c := ps_coprime _ _ _ hp hs hu
  obtain ⟨a,b⟩ := mem_Icc.mp hu
  have hpu : p*u ≤ N := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp b
  have x := coeff_totient N (p*u) (Nat.mul_pos hp.pos a) hpu
  rw [Nat.totient_mul c,Nat.cast_mul,Nat.cast_mul] at x
  have hp0 := hp.pos
  have ht := Nat.totient_pos.mpr hp0
  have hu' := Nat.totient_pos.mpr a
  have v : (p:ℝ) ≤ 2*p.totient := by
    exact_mod_cast (show p ≤ 2*p.totient by rw [Nat.totient_prime hp];have := hp.two_le; omega)
  have t : (p:ℝ)*puCost N p u ≤ 14*((u:ℝ)/u.totient) := by
    unfold puCost trueCoeff
    rw [mul_left_comm,mul_comm _ ((p:ℝ)*u)]
    apply x.trans
    field_simp
    nlinarith
  apply (pow_le_pow_left₀ (by unfold puCost; positivity) t 2).trans
  rw [env_eq _ _ a b,mul_pow]
  norm_num
  exact totient_factor u a

theorem pu_energy (N p : ℕ) (hp : p.Prime) (hs : N < p^2) :
    (∑ u ∈ Icc 1 (N/p), puCost N p u)^2 * (p:ℝ)^4 ≤ 196*Real.exp 6*N^2 := by
  let m := N/p
  have a : (∑ u ∈ Icc 1 m, (p*puCost N p u)^2) ≤ 196*Real.exp 6*m := by
    apply le_trans (sum_le_sum fun u hu => pu_square N p u hp hs hu)
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((flat_bound (primesTo m) (fun i h => (mem_filter.mp h).2) m).trans
      (mul_le_mul_of_nonneg_right (prod_bound m) (Nat.cast_nonneg m))) (by norm_num)
  have b := sum_mul_sq_le_sq_mul_sq (Icc 1 m) (fun _ => (1:ℝ)) (fun u => p*puCost N p u)
  simp only [one_mul,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at b
  have v := b.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m))
  rw [← mul_sum] at v
  have t : (m:ℝ)*p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2)
    (show 0 ≤ 196*Real.exp 6 by positivity)
  change (∑ u ∈ Icc 1 m, puCost N p u)^2 * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg (p:ℝ))]

def bigP (N G : ℕ) := (Icc 1 N).filter (fun p => p.Prime ∧ G ≤ p)
lemma big_unique (N G a p r : ℕ) (hg : N < G^2) (ha : 0 < a) (han : a ≤ N)
    (hp : p ∈ bigP N G) (hr : r ∈ bigP N G) (d : p ∣ a) (e : r ∣ a) : p = r := by
  by_contra b
  obtain ⟨_,i,j⟩ := mem_filter.mp hp
  obtain ⟨_,k,l⟩ := mem_filter.mp hr
  have z := ((Nat.coprime_primes i k).mpr b).mul_dvd_of_dvd_of_dvd d e
  have v := (Nat.mul_le_mul j l).trans ((Nat.le_of_dvd ha z).trans han)
  rw [sq] at hg; omega

lemma collision_sum (N G s t M : ℕ) (hg : N < G^2) (hm : M ≤ N) :
    (∑ p ∈ bigP N G, collision p s t M / p) ≤ 1 := by
  by_cases h : ∃ p ∈ bigP N G, s+t<M ∧ p ∣ M-(s+t)
  · obtain ⟨p,hp,u,v⟩ := h
    rw [sum_eq_single_of_mem p hp]
    · have h0 := (mem_filter.mp hp).2.1.pos
      rw [collision,ite_eq_left ⟨u,v⟩,div_self (by positivity)]
    · intro r hr hne
      rw [collision,ite_eq_right (by
        intro e;exact hne (big_unique N G _ _ _ hg (by omega : 0 < M-(s+t))
          (by omega) hr hp e.2 v)),zero_div]
  · push Not at h
    rw [sum_eq_zero (fun p hp => by
      rw [collision,ite_eq_right (by exact fun e => h p hp e.1 e.2),zero_div])]
    norm_num

lemma weighted_collision (N G h M : ℕ) (hg : N < G^2) (hm : M ≤ N) (hn : 1 ≤ N) :
    (∑ p ∈ bigP N G, totalCollision p h M / p) ≤ 20*(h:ℝ)^2*(1+Real.log N) := by
  have a : (∑ p ∈ bigP N G, 1/(p:ℝ)) ≤ 1+Real.log N := by
    apply (sum_le_sum_of_subset_of_nonneg (show bigP N G ⊆ Icc 1 N from filter_subset _ _)
      (by intros;positivity : ∀ i ∈ Icc 1 N, i ∉ bigP N G → 0 ≤ 1/(i:ℝ))).trans
    simpa using multiple_harmonic N 1 (by decide)
  have l : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
  unfold totalCollision
  simp_rw [sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ range (2*h), ∑ _t ∈ range (2*h), 5*(1+Real.log N) := by
      refine sum_le_sum fun s _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      simp_rw [add_div,sum_add_distrib]
      have v := collision_sum N G s t M hg hm
      have x := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 4)
      rw [mul_sum] at x
      simp_rw [← mul_div_assoc,mul_one] at x
      linarith
    _ = _ := by simp [sum_const];ring

end
end TriangleSpectrum
#print axioms TriangleSpectrum.weighted_collision
