import BlueSelberg
open Finset
open scoped ArithmeticFunction.Moebius
namespace BlueMobius
noncomputable section

lemma mult_index (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 (N/d), f (d*k)) = ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), f n := by
  apply sum_bij (fun k _ => d*k)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩,
      dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨a,⟨k,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp a
    refine ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,rfl⟩
    exact Nat.pos_of_mul_pos_left h1
  · intros; rfl

lemma moeb_sum (n : ℕ) : (∑ d ∈ n.divisors, (μ d:ℝ)) = if n = 1 then 1 else 0 := by
  rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta]
  by_cases h : n = 1 <;> simp [h]

theorem convolution (N : ℕ) (hn : 0 < N) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, (μ d:ℝ) * ∑ k ∈ Icc 1 (N/d), f (d*k)) = f 1 := by
  calc
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then (μ d:ℝ)*f n else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [mult_index N d (mem_Icc.mp hd).1 f,← sum_filter,mul_sum]
    _ = ∑ n ∈ Icc 1 N, if n = 1 then f 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun n h => ?_
      obtain ⟨hn',hnN⟩ := mem_Icc.mp h
      have se : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun e => ⟨e.2,by omega⟩, fun e =>
          ⟨⟨Nat.pos_of_dvd_of_pos e.1 hn',(Nat.le_of_dvd hn' e.1).trans hnN⟩,e.1⟩⟩
      rw [← sum_filter,se,← sum_mul,moeb_sum]
      split <;> simp_all only [one_mul,zero_mul]
    _ = _ := by simp [hn.ne']

lemma floor_sum (N : ℕ) (hn : 0 < N) :
    (∑ d ∈ Icc 1 N, (μ d:ℝ) * ↑(N/d:ℕ)) = 1 := by
  simpa using convolution N hn (fun _ => (1:ℝ))

lemma harmonic_sum (N : ℕ) (hn : 0 < N) :
    (∑ d ∈ Icc 1 N, ((μ d:ℝ)/d) * (harmonic (N/d):ℝ)) = 1 := by
  have h := convolution N hn (fun i => (i:ℝ)⁻¹)
  simp only [Nat.cast_mul,mul_inv,← mul_sum,← mul_assoc, Nat.cast_one,inv_one] at h
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv] using h

lemma mu_unit (d : ℕ) : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

lemma floor_interval (N d : ℕ) (hd : 0 < d) :
    ↑(N/d:ℕ) ≤ (N:ℝ)/d ∧ (N:ℝ)/d < ↑(N/d:ℕ)+1 := by
  have hp : (0:ℝ) < d := by positivity
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self N d
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hd

def M (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, (μ d:ℝ)/d

theorem M_bound (N : ℕ) (hn : 0 < N) : |M N| ≤ 2 := by
  have e : |(N:ℝ)*M N-1| ≤ N := by
    unfold M
    rw [← floor_sum N hn,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 N, (1:ℝ) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨l,u⟩ := floor_interval N d (mem_Icc.mp hd).1
        rw [show (N:ℝ)*((μ d:ℝ)/d)-(μ d:ℝ)*↑(N/d:ℕ) =
          (μ d:ℝ)*((N:ℝ)/d-↑(N/d:ℕ)) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr l) (mu_unit d)).trans (by linarith)
      _ = _ := by simp
  have hp : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [abs_le] at e ⊢
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

lemma harmonic_gap (N d : ℕ) (hd : 0 < d) (he : d ≤ N) :
    |(harmonic (N/d):ℝ) - Real.log ((N:ℝ)/d) - Real.eulerMascheroniConstant| ≤ 2*d/N := by
  let k := N/d
  have hk : 0 < k := Nat.div_pos he hd
  have hp : (0:ℝ) < k := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have hN : 0 < N := by omega
  obtain ⟨a,b⟩ := floor_interval N d hd
  change (k:ℝ) ≤ _ at a
  change _ < (k:ℝ)+1 at b
  have s := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have t := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [Real.eulerMascheroniSeq] at s
  rw [Real.eulerMascheroniSeq',ite_eq_right hk.ne'] at t
  have l := Real.log_le_log hp a
  have u := Real.log_le_log (by positivity : (0:ℝ) < N/d) b.le
  have j : Real.log ((k:ℝ)+1) - Real.log k ≤ 1 / k := by
    rw [← Real.log_div (by positivity) hp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  have z : (1:ℝ)/k ≤ 2*d/N := by
    have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hd'] at b
    field_simp
    nlinarith
  change |(harmonic k:ℝ) - _ - _| ≤ _
  rw [abs_le]
  constructor <;> linarith

def F (n : ℕ) (x : ℝ) : ℝ := ∑ d ∈ Icc 1 n, (μ d:ℝ)/d * Real.log (x/d)

theorem F_integer (N : ℕ) (hn : 0 < N) : |F N N| ≤ 5 := by
  have e : |1 - F N N - Real.eulerMascheroniConstant * M N| ≤ 2 := by
    unfold F M
    rw [← harmonic_sum N hn,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 N, (2:ℝ)/N := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨a,b⟩ := mem_Icc.mp hd
        have hd' : (0:ℝ) < d := by exact_mod_cast a
        rw [show (μ d:ℝ)/d * (harmonic (N/d):ℝ) - (μ d:ℝ)/d * Real.log ((N:ℝ)/d)
            - Real.eulerMascheroniConstant * ((μ d:ℝ)/d) = (μ d:ℝ)/d *
            ((harmonic (N/d):ℝ) - Real.log ((N:ℝ)/d) - Real.eulerMascheroniConstant) by ring,
            abs_mul,abs_div,abs_of_pos hd']
        apply (mul_le_mul (div_le_div_of_nonneg_right (mu_unit d) hd'.le) (harmonic_gap N d a b)
          (abs_nonneg _) (by positivity)).trans
        exact le_of_eq (by field_simp)
      _ = _ := by simp; field_simp
  have g : |Real.eulerMascheroniConstant * M N| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant] : 0 < Real.eulerMascheroniConstant)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])).trans (M_bound N hn)
  rw [abs_le] at e g ⊢
  constructor <;> linarith

theorem F_real (N : ℕ) (x : ℝ) (low : N ≤ x) (hi : x < N+1) :
    |F N x| ≤ 7 := by
  by_cases h : N = 0
  · simp [h,F]
  have hn : 0 < N := Nat.pos_of_ne_zero h
  have hp : (0:ℝ) < N := by positivity
  have hx : 0 < x := by linarith
  have hl : 0 ≤ Real.log (x/N) := Real.log_nonneg ((one_le_div hp).mpr low)
  have hu : Real.log (x/N) ≤ 1 := by
    have he : x / N ≤ 2 := (div_le_iff₀ hp).mpr (by
      have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
      linarith)
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have e : F N x = F N N + M N * Real.log (x/N) := by
    unfold F M
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [Real.log_div hx.ne' hd0.ne',Real.log_div hp.ne' hd0.ne',Real.log_div hx.ne' hp.ne']
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hl]
  linarith [F_integer N hn, (mul_le_of_le_one_right (abs_nonneg (M N)) hu).trans (M_bound N hn)]

end
end BlueMobius
#print axioms BlueMobius.F_integer
#print axioms BlueMobius.F_real
