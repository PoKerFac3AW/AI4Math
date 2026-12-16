import TriangleMerged
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem all_cost (D E : ℕ) (he : 1 ≤ E) :
    (∑ p ∈ primeBlock D E, vonMangoldt p ^ 2 / (p:ℝ)) ≤ 2 * Real.log E ^ 2 := by
  have pos : (0:ℝ) < E := by exact_mod_cast he
  have l := Real.log_nonneg (show (1:ℝ) ≤ E by exact_mod_cast he)
  have hsum : (∑ p ∈ primeBlock D E, vonMangoldt p * ((E/p:ℕ):ℝ)) ≤ (E:ℝ) * Real.log E := by
    simp_rw [← multiples,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 E, Real.log E := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨a,b⟩ := mem_Ioc.mp hn
        apply le_trans _ (Real.log_le_log (by exact_mod_cast a : (0:ℝ)<n) (by exact_mod_cast b : (n:ℝ) ≤ E))
        rw [← vonMangoldt_sum]
        have eq : (∑ p ∈ primeBlock D E, vonMangoldt p * hit p n) =
            ∑ p ∈ (primeBlock D E).filter (· ∣ n), vonMangoldt p := by simp [sum_filter,hit]
        rw [eq]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        exact fun p hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,a.ne'⟩
      _ = _ := by simp [Nat.card_Ioc]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primeBlock D E, 2 * Real.log E * (vonMangoldt p * ((E/p:ℕ):ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,pr⟩ := mem_filter.mp hp
      have b := (mem_Ioc.mp h).2
      have p0 : (0:ℝ) < p := by exact_mod_cast pr.pos
      have le := Real.log_le_log p0 (by exact_mod_cast b : (p:ℝ) ≤ E)
      have lp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.pos)
      have hf : (E:ℝ)/p ≤ 2*((E/p:ℕ):ℝ) := by
        rw [div_le_iff₀ p0]
        have a := Nat.div_add_mod E p
        have c := Nat.mod_lt E pr.pos
        have d := Nat.mul_le_mul_left p (Nat.div_pos b pr.pos)
        rw [Nat.mul_one] at d
        rw [mul_assoc,mul_comm ((E/p:ℕ):ℝ)]
        exact_mod_cast (show E ≤ 2*(p*(E/p)) by omega)
      rw [vonMangoldt_apply_prime pr]
      calc
        _ = ((E:ℝ)/p)*Real.log p*Real.log p := by ring
        _ ≤ 2*((E/p:ℕ):ℝ)*Real.log E*Real.log p := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*Real.log E)).trans (le_of_eq (by ring))
theorem total_window (A w : ℕ → ℝ) (M B N H P Q : ℕ)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (fun x => primeMass P x - primeMass Q x))^2 ≤
      (2 * Real.log Q ^ 2) *
      (4 * (∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  have he : (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (fun x => primeMass P x - primeMass Q x)) =
      ∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (primeLayer (primeBlock P Q)) := by
    refine sum_congr rfl fun n h => ?_
    have := (mem_Ioc.mp h).2
    unfold osc
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    dsimp only
    rw [block_eq P Q _ hp (by omega),block_eq P Q _ hp (by omega)]
  rw [he]
  apply (sieve_window A w M B N H Q _ (by omega) hb hq (block_sub P Q) (by
    intro p h
    have := (mem_Ioc.mp (mem_filter.mp h).1).1; omega)).trans
  have h : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  exact mul_le_mul_of_nonneg_right (all_cost P Q hq) (by positivity)
theorem total_energy (w : ℕ → ℝ) (M B N H P Q : ℕ)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), ripple P Q H w (N-n) ^ 2) ≤
      8 * Real.log Q ^ 2 * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(Q:ℝ)^2) := by
  let A := fun n => ripple P Q H w (N-n)
  have ht := total_window A w M B N H P Q hn hb hq hp hh
  change (∑ n ∈ Ioc M (M+B), A n * A n)^2 ≤ _ at ht
  simp only [← sq] at ht
  by_cases hz : (∑ n ∈ Ioc M (M+B), A n ^ 2) = 0
  · change (∑ n ∈ Ioc M (M+B), A n ^ 2) ≤ _
    rw [hz]
    have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
    positivity
  have hpos := lt_of_le_of_ne (sum_nonneg (s := Ioc M (M+B)) (fun n _ => sq_nonneg (A n))) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hpos
  change (∑ n ∈ Ioc M (M+B), A n ^ 2) * _ ≤ _
  rw [← sq]
  exact ht.trans (le_of_eq (by ring))

theorem total_abs (D E P Q N L B H : ℕ) (w : ℕ → ℝ)
    (hd : D ≤ E) (hp : P ≤ Q) (hn : L+B+H+E < N) (hb : 1 ≤ B)
    (he : 1 ≤ E) (hh : H ≤ D+1) (hw : ∀ i < H, |w i| ≤ 1) :
    (∑ n ∈ Ioc L (L+B), |strip P Q n * ripple D E H w (N-n)|)^2 ≤
      8 * Real.log N ^ 4 * ((B:ℝ) * (B+(E:ℝ)^2) * H) := by
  have hE : (1:ℝ) ≤ E := by exact_mod_cast he
  have hN : (E:ℝ) ≤ N := by exact_mod_cast (show E ≤ N by omega)
  have lE := Real.log_nonneg hE
  have lN := Real.log_nonneg (hE.trans hN)
  have leE := Real.log_le_log (by linarith : (0:ℝ) < E) hN
  have hw' : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a,b⟩ := abs_le.mp (hw i (mem_range.mp hi)); nlinarith
      _ = _ := by simp
  have a : (∑ n ∈ Ioc L (L+B), |strip P Q n|^2) ≤ (B:ℝ)*Real.log N ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Ioc L (L+B), Real.log N ^ 2 := by
        refine sum_le_sum fun n h => ?_
        obtain ⟨u,v⟩ := mem_Ioc.mp h
        exact pow_le_pow_left₀ (abs_nonneg _) (strip_log P Q n N hp (by omega) (by omega)) 2
      _ = _ := by simp [Nat.card_Ioc]
  have b : (∑ n ∈ Ioc L (L+B), |ripple D E H w (N-n)|^2) ≤
      8 * Real.log N ^ 2 * H * ((B:ℝ)+(E:ℝ)^2) := by
    simp only [sq_abs]
    apply (total_energy w L B N H D E hn hb he hd hh).trans
    have h0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
    gcongr; linarith
  simp only [abs_mul]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply (mul_le_mul a b (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem total_budget (D E P Q N M B L H : ℕ) (w : ℕ → ℝ)
    (hd : D ≤ E) (hp : P ≤ Q) (hn : N=M+B+L+1) (hm : H+E ≤ M) (hl : H ≤ L)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hh : H ≤ D+1) (hw : ∀ i < H, |w i| ≤ 1)
    (size : ((B*(B+E^2)*H:ℕ):ℝ) * Real.log N ^ 2 ≤ (N:ℝ)^2) :
    |localPair D E P Q N M B H w| ≤ 4 * N * Real.log N + 2 * (H:ℝ)^2 * Real.log (↑(N+H:ℕ)) ^ 2 := by
  have lN := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have z := total_abs D E P Q N L B H w hd hp (by omega) hb he hh hw
  have a : |localPair P Q D E N L B H w| ≤ 4 * N * Real.log N := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    apply z.trans
    push_cast at size
    calc
      _ = 8 * Real.log N ^ 2 * ((B:ℝ)*(B+(E:ℝ)^2)*H*Real.log N^2) := by ring
      _ ≤ 16 * Real.log N ^ 2 * (N:ℝ)^2 := by gcongr; norm_num
      _ = _ := by ring
  have b := flip_error D E P Q N M B L H w hd hp hn (by omega) hl hw
  have c := abs_add_le (localPair D E P Q N M B H w - localPair P Q D E N L B H w) (localPair P Q D E N L B H w)
  rw [sub_add_cancel] at c
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.total_abs
#print axioms TrianglePrimitive.total_budget
