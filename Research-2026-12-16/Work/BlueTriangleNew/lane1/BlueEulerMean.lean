import BlueEuler
open Finset TriangleSpectrum
namespace BlueMobius
noncomputable section

def factor (p : ℕ) : ℝ := 1 + 6 / (p:ℝ)
def env (s : Finset ℕ) (q : ℕ) : ℝ := ∏ p ∈ s, if p ∣ q then factor p else 1
def mass (s : Finset ℕ) (N : ℕ) : ℝ := ∑ q ∈ Icc 1 N, env s q / q

lemma env_pos (s : Finset ℕ) (q : ℕ) : 0 ≤ env s q := by
  refine prod_nonneg fun p hp => ?_
  unfold factor; split <;> positivity

lemma env_mul (s : Finset ℕ) (p q : ℕ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) :
    env s (p*q) = env s q := by
  unfold env
  refine prod_congr rfl fun a he => ?_
  have notd : ¬a ∣ p := fun d => ha (((Nat.prime_dvd_prime_iff_eq (hs a he) hp).mp d) ▸ he)
  simp [(hs a he).dvd_mul,notd]

lemma mass_insert (s : Finset ℕ) (N p : ℕ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) :
    mass (insert p s) N = mass s N + 6/(p:ℝ)^2 * mass s (N/p) := by
  have e (q : ℕ) : env (insert p s) q / q =
      env s q / q + (if p ∣ q then (6/(p:ℝ)) * (env s q / q) else 0) := by
    unfold env
    rw [prod_insert ha]
    split <;> simp [factor]; ring
  unfold mass
  simp_rw [e]
  rw [sum_add_distrib,← sum_filter,← mult_index N p hp.pos (fun q => (6/(p:ℝ)) * (env s q / q)),mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [env_mul s p i hp ha hs,Nat.cast_mul]
  ring

theorem mass_bound (s : Finset ℕ) (hs : ∀ a ∈ s, a.Prime) (N : ℕ) :
    mass s N ≤ (∏ p ∈ s, (1+6/(p:ℝ)^2))*(harmonic N:ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [mass,env,harmonic_eq_sum_Icc]
  | @insert p s ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, a.Prime := fun a he => hs a (mem_insert_of_mem he)
    have sub : mass s (N/p) ≤ mass s N := by
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self N p))
      exact fun i _ _ => div_nonneg (env_pos s i) (Nat.cast_nonneg _)
    rw [mass_insert s N p hp ha hs',prod_insert ha,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs') (by positivity : 0 ≤ 1+6/(p:ℝ)^2))
    linarith [mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ 6/(p:ℝ)^2)]

lemma elementary (x : ℝ) (hx : 2 ≤ x) : ((1-x⁻¹)⁻¹)^2 ≤ 1 + 6 / x := by
  have hp : 0 < x := by linarith
  have hd : 0 < x - 1 := by linarith
  rw [show (1 - x⁻¹)⁻¹ = x/(x-1) by rw [show 1-x⁻¹=(x-1)/x by field_simp]; exact inv_div _ _]
  rw [div_pow,div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 4*x-3)]

lemma totient_factor (q : ℕ) (hq : 0 < q) :
    ((q:ℝ)/q.totient)^2 ≤ ∏ p ∈ q.primeFactors, factor p := by
  have eq : (q.totient:ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have e := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa using e
  rw [eq,mul_comm (q:ℝ) _,← div_div,div_right_comm,div_self (by positivity : (q:ℝ) ≠ 0),
    one_div,← prod_inv_distrib,← prod_pow]
  refine prod_le_prod₀ (fun i _ => sq_nonneg _) fun p hp => elementary _ ?_
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le

def primesTo (N : ℕ) := (Icc 2 N).filter Nat.Prime

lemma env_eq (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    env (primesTo N) q = ∏ p ∈ q.primeFactors, factor p := by
  have se : (primesTo N).filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [primesTo,mem_filter,mem_Icc,Nat.mem_primeFactors]
    exact ⟨fun a => ⟨a.1.2,a.2,hq.ne'⟩,fun a => ⟨⟨⟨a.1.two_le,(Nat.le_of_dvd hq a.2.1).trans hqN⟩,a.1⟩,a.2.1⟩⟩
  rw [env,← prod_filter,se]

lemma reciprocal_sq (N : ℕ) : (∑ p ∈ Icc 2 N, 1/(p:ℝ)^2) ≤ 1 := by
  have eq : Icc 2 N = (range (N-1)).image (fun i => i+2) := by
    ext p; simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro h; exact ⟨p-2,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩; omega
  rw [eq,sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
  calc
    _ ≤ ∑ i ∈ range (N-1), (1/((i:ℝ)+1)-1/(↑(i+1:ℕ)+1)) := by
      refine sum_le_sum fun i _ => ?_
      push_cast
      rw [show (i:ℝ)+1+1=i+2 by ring]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1))]
      simp only [Nat.cast_zero,zero_add,div_one]
      exact sub_le_self _ (by positivity)

lemma prod_bound (N : ℕ) : (∏ p ∈ primesTo N, (1+6/(p:ℝ)^2)) ≤ Real.exp 6 := by
  have z : (∑ p ∈ primesTo N, 1/(p:ℝ)^2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans (reciprocal_sq N)
  calc
    _ ≤ ∏ p ∈ primesTo N, Real.exp (6 * (1/(p:ℝ)^2)) := by
      refine prod_le_prod₀ (fun i _ => by positivity) fun p _ => ?_
      apply le_trans _ (Real.add_one_le_exp _)
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum]
      exact Real.exp_le_exp_of_le (by linarith)

theorem true_weight (N : ℕ) :
    (∑ q ∈ Icc 1 N, (q:ℝ)*‖coeff N (selbergW N) q‖^2) ≤
      (49 * Real.exp 6) * (1 + Real.log N) := by
  calc
    _ ≤ 49 * mass (primesTo N) N := by
      unfold mass
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0,hqN⟩ := mem_Icc.mp hq
      have hp : (0:ℝ) < q := by exact_mod_cast hq0
      have a := pow_le_pow_left₀ (by positivity) (coeff_totient N q hq0 hqN) 2
      rw [env_eq N q hq0 hqN,← mul_div_assoc,le_div_iff₀ hp]
      linarith [totient_factor q hq0]
    _ ≤ _ := by
      have h := mass_bound (primesTo N) (fun i h => (mem_filter.mp h).2) N
      have hn : 0 ≤ (harmonic N:ℝ) := by rw [harmonic_eq_sum_Icc]; positivity
      have e := mul_le_mul (prod_bound N) (harmonic_le_one_add_log N) hn (Real.exp_pos 6).le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.trans e) (by norm_num)

end
end BlueMobius
#print axioms BlueMobius.true_weight
