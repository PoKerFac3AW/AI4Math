import TriangleBox
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem label_cost (P Q : ℕ) : (∑ p ∈ primeBlock P Q, vonMangoldt p) ≤ Real.log 4 * Q := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q))
  rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
  have sub : primeBlock P Q ⊆ (Icc 0 Q).filter Nat.Prime := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp h).2⟩,hp⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ hp _ =>
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.pos)))
  exact le_of_eq (sum_congr rfl fun p h => vonMangoldt_apply_prime (mem_filter.mp h).2)

theorem label_mean (D E : ℕ) (he : 1 ≤ E) (hd : E ≤ 2*D) :
    (∑ p ∈ primeBlock D E, vonMangoldt p / (p:ℝ)) ≤ 2 * Real.log 4 := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast he : (0:ℝ) < E)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primeBlock D E, 2 * vonMangoldt p := by
      refine sum_le_sum fun p hp => ?_
      have a := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have b : (E:ℝ) ≤ 2*p := by exact_mod_cast (show E ≤ 2*p by omega)
      rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast (mem_filter.mp hp).2.pos : (0:ℝ) < p)]
      exact (mul_le_mul_of_nonneg_right b vonMangoldt_nonneg).trans (le_of_eq (by ring))
    _ ≤ _ := by rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left (label_cost D E) (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem interval_diff (M B X Y p : ℕ) (hx : M+B < X) (hy : M+B < Y) (hp : 0 < p) :
    |∑ n ∈ Ioc M (M+B), (hit p (X-n) - hit p (Y-n))| ≤ 1 := by
  apply le_trans _ (shifted_gap p (X-(M+B)-1) (Y-(M+B)-1) B hp)
  apply le_of_eq
  congr 1
  refine sum_bij (fun n _ => M+B-n) ?_ ?_ ?_ ?_
  · intro n h; simp only [mem_Ioc,mem_range] at *; omega
  · intro i hi j hj he; simp only [mem_Ioc] at *; omega
  · intro i hi; refine ⟨M+B-i,?_,?_⟩ <;> simp only [mem_range,mem_Ioc] at * <;> omega
  · intro n h; have := (mem_Ioc.mp h).2
    unfold atom
    rw [show X-(M+B)-1+(M+B-n)+1=X-n by omega,show Y-(M+B)-1+(M+B-n)+1=Y-n by omega]

theorem ripple_total (P Q N M B H : ℕ) (v : ℕ → ℝ) (hp : P ≤ Q) (hn : M+B+H+Q < N)
    (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ)) :
    |∑ n ∈ Ioc M (M+B), ripple P Q H v (N-n)| ≤ (H:ℝ) * (Real.log 4 * Q) := by
  have hw : (∑ i ∈ range H, |v i|) ≤ (H:ℝ) := by
    have cs := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun i => |v i|)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at cs
    exact le_of_sq_le_sq (cs.trans (by rw [sq (H:ℝ)]; gcongr)) (by positivity)
  unfold ripple osc
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he (n : ℕ) (h : n ∈ Ioc M (M+B)) : strip P Q (N-n+i+1) - strip P Q (N-n-(i+1)) =
      ∑ p ∈ primeBlock P Q, vonMangoldt p * (hit p (N+i+1-n) - hit p (N-(i+1)-n)) := by
    have := (mem_Ioc.mp h).2
    unfold strip
    rw [block_eq P Q _ hp (by omega),block_eq P Q _ hp (by omega),primeLayer,primeLayer,← sum_sub_distrib]
    rw [show N-n+i+1=N+i+1-n by omega,show N-n-(i+1)=N-(i+1)-n by omega]
    exact sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  rw [sum_congr rfl he,sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (label_cost P Q)
  refine sum_le_sum fun p h => ?_
  rw [← mul_sum,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (interval_diff M B _ _ p (by omega) (by omega) (mem_filter.mp h).2.pos)

theorem raw_mean (D E P Q N M B H : ℕ) (v : ℕ → ℝ)
    (hm : E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ)) (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    |(∑ i ∈ range H, localPair D E P Q (N+i) (M+i) B H v) / (H:ℝ)| ≤
      10 * Real.log 4 * Real.log N * N := by
  have h := mean_long D E P Q N M B H v hm hn hb hh he hd hed hl hq hp hqp hr hv hes hqs
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hH.ne'] at h
  have hbase : |baseline D E P Q N M B H v| ≤ 2 * Real.log 4 * Real.log N * N := by
    unfold baseline
    rw [abs_mul,abs_of_nonneg (sum_nonneg (s := primeBlock D E) (fun p _ => div_nonneg (vonMangoldt_nonneg (n := p)) (Nat.cast_nonneg p)))]
    by_cases eq : P = Q
    · subst P
      simp [ripple,osc,strip]
      positivity
    have h4 : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 4) h4
    have hprod : (H:ℝ)*Q ≤ N := by
      exact_mod_cast (show H*Q ≤ N by
        exact (Nat.mul_le_mul_right Q (show H ≤ Q by omega)).trans (by simpa [sq] using hqs))
    apply (mul_le_mul (label_mean D E he hed) (ripple_total P Q N M B H v hp hn hv) (abs_nonneg _) (by positivity)).trans
    calc
      _ = 2 * Real.log 4 * Real.log 4 * ((H:ℝ)*Q) := by ring
      _ ≤ _ := by gcongr
  generalize (∑ i ∈ range H, localPair D E P Q (N+i) (M+i) B H v) / (H:ℝ) = x at *
  have a := abs_add_le (x - baseline D E P Q N M B H v) (baseline D E P Q N M B H v)
  rw [sub_add_cancel] at a
  linarith

def correction (F : ℕ → ℝ) (H : ℕ) :=
  (∑ j ∈ range H, ((H:ℝ) - (j:ℝ) - 1) * (F j - F (j+1))) / H

theorem center_exact (F : ℕ → ℝ) (H : ℕ) (hh : 0 < H) :
    F 0 = (∑ i ∈ range H, F i) / H + correction F H := by
  let G := fun j : ℕ => ((H:ℝ) - j) * F j
  have a : ∀ j : ℕ, F j + ((H:ℝ) - j - 1) * (F j - F (j+1)) = G j - G (j+1) := by
    intro j; unfold G; push_cast; ring
  unfold correction
  rw [← add_div,← sum_add_distrib]
  simp_rw [a]
  rw [sum_range_sub']
  unfold G
  simp [mul_div_cancel_left₀ _ (show (H:ℝ) ≠ 0 by positivity)]

theorem center_bound (D E P Q N M B H : ℕ) (v : ℕ → ℝ)
    (hm : E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ)) (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    |localPair D E P Q N M B H v| ≤ 10 * Real.log 4 * Real.log N * N +
      |correction (fun i => localPair D E P Q (N+i) (M+i) B H v) H| := by
  let F := fun i => localPair D E P Q (N+i) (M+i) B H v
  change |F 0| ≤ _
  rw [center_exact F H hh]
  exact (abs_add_le _ _).trans (add_le_add (raw_mean D E P Q N M B H v hm hn hb hh he hd hed hl hq hp hqp hr hv hes hqs) le_rfl)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.raw_mean
#print axioms TrianglePrimitive.center_bound
