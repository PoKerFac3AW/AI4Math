import TriangleSplit
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem strip_log (D E n T : ℕ) (h : D ≤ E) (hn : 0 < n) (ht : n ≤ T) :
    |strip D E n| ≤ Real.log T := by
  rw [strip_formula D E n h]
  have eq : (∑ p ∈ (primesAbove D n).filter (· ≤ E), Real.log p) =
      ∑ p ∈ (primesAbove D n).filter (· ≤ E), vonMangoldt p :=
    sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hp).1).2).symm
  rw [eq,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans _ (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n) (by exact_mod_cast ht))
  rw [← vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p hp
  simp only [primesAbove,mem_filter,Nat.mem_properDivisors] at hp
  exact Nat.mem_divisors.mpr ⟨hp.1.1.1.1,hn.ne'⟩

def diagRow (D E P Q X M B : ℕ) := ∑ n ∈ Ioc M (M+B), strip D E n * strip P Q (X-n)

theorem flip_row (D E P Q X M B L : ℕ) (hx : X=M+B+L+1) :
    diagRow D E P Q X M B = diagRow P Q D E X L B := by
  unfold diagRow
  refine sum_bij (fun n _ => X-n) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc] at *; omega
  · intro i hi j hj he; simp only [mem_Ioc] at *; omega
  · intro j hj; refine ⟨X-j,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
  · intro i hi; have := (mem_Ioc.mp hi).2
    rw [Nat.sub_sub_self (show i ≤ X by omega),mul_comm]

theorem range_row (f : ℕ → ℝ) (M B : ℕ) :
    (∑ n ∈ Ioc M (M+B), f n) = ∑ i ∈ range B, f (M+i+1) := by
  symm
  refine sum_bij (fun i _ => M+i+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; simp only [mem_range,mem_Ioc] at *; omega
  · intro i _ j _ h; omega
  · intro n hn; refine ⟨n-M-1,?_,?_⟩ <;> simp only [mem_range,mem_Ioc] at * <;> omega

theorem row_step (D E P Q X M B J T : ℕ) (hd : D ≤ E) (hp : P ≤ Q)
    (hx : M+J+B < X) (ht : X ≤ T) :
    |diagRow D E P Q X (M+J) B - diagRow D E P Q X M B| ≤ (J:ℝ) * Real.log T ^ 2 := by
  let f := fun i => strip D E (M+i+1) * strip P Q (X-(M+i+1))
  have cost (K : ℕ) (hk : K ≤ B) : (∑ i ∈ range J, f (K+i)) ∈ Set.Icc (0:ℝ) (J * Real.log T ^ 2) := by
    have single (i : ℕ) (hi : i ∈ range J) : f (K+i) ∈ Set.Icc (0:ℝ) (Real.log T ^ 2) := by
      have := mem_range.mp hi
      constructor
      · unfold f
        rw [strip_formula D E _ hd,strip_formula P Q _ hp]
        apply mul_nonneg <;> apply sum_nonneg <;> intro p h <;>
          exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp h).1).2.pos)
      · apply (le_abs_self _).trans
        unfold f
        rw [abs_mul,sq]
        exact mul_le_mul (strip_log D E _ T hd (by omega) (by omega)) (strip_log P Q _ T hp (by omega) (by omega)) (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))
    refine ⟨sum_nonneg fun i hi => (single i hi).1,?_⟩
    simpa using (sum_le_sum (s := range J) (fun i hi => (single i hi).2))
  have a := cost B le_rfl
  have b := cost 0 (Nat.zero_le _)
  simp only [zero_add,Set.mem_Icc] at a b
  have z := sum_range_add f J B
  rw [Nat.add_comm J B,sum_range_add f B J] at z
  unfold diagRow
  rw [range_row,range_row]
  simp only [Nat.add_assoc M J]
  change |(∑ i ∈ range B, f (J+i)) - ∑ i ∈ range B, f i| ≤ _
  rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem rows_expand (D E P Q N M B H : ℕ) (w : ℕ → ℝ) (hn : M+B+H ≤ N) :
    localPair D E P Q N M B H w = ∑ i ∈ range H, w i *
      (diagRow D E P Q (N+(i+1)) M B - diagRow D E P Q (N-(i+1)) M B) := by
  unfold localPair osc diagRow
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn' => ?_
  have := (mem_Ioc.mp hn').2
  rw [show N-n+i+1=N+(i+1)-n by omega, show N-n-(i+1)=N-(i+1)-n by omega]
  ring

theorem flip_error (D E P Q N M B L H : ℕ) (w : ℕ → ℝ) (hd : D ≤ E) (hp : P ≤ Q)
    (hn : N=M+B+L+1) (hm : H ≤ M) (hl : H ≤ L) (hw : ∀ i < H, |w i| ≤ 1) :
    |localPair D E P Q N M B H w - localPair P Q D E N L B H w| ≤
      2 * (H:ℝ)^2 * Real.log (↑(N+H:ℕ)) ^ 2 := by
  rw [rows_expand D E P Q N M B H w (by omega),rows_expand P Q D E N L B H w (by omega),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let K := Real.log (↑(N+H:ℕ)) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  have eq : (∑ _i ∈ range H, 2 * (H:ℝ) * K) = 2 * (H:ℝ)^2 * K := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  apply le_trans _ (le_of_eq eq)
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  have a := row_step P Q D E (N+(i+1)) L B (i+1) (N+H) hp hd (by omega) (by omega)
  have b := row_step P Q D E (N-(i+1)) (L-(i+1)) B (i+1) (N+H) hp hd (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : i+1 ≤ L)] at b
  rw [flip_row D E P Q _ M B (L+(i+1)) (by omega),flip_row D E P Q _ M B (L-(i+1)) (by omega),← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hw i h)).trans
  have ht : ((i+1:ℕ):ℝ)*K ≤ (H:ℝ)*K := mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ H from h)) hK
  obtain ⟨a1,a2⟩ := abs_le.mp (a.trans ht)
  obtain ⟨b1,b2⟩ := abs_le.mp (b.trans ht)
  rw [abs_le]; constructor <;> linarith

theorem switched_budget (D E P Q N M B L H : ℕ) (w : ℕ → ℝ) (hd : D ≤ E) (hp : P ≤ Q)
    (hn : N=M+B+L+1) (hm : H+E ≤ M) (hl : H ≤ L) (hw : ∀ i < H, |w i| ≤ 1)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hq : 1 ≤ Q) (hr : E ≤ 2*D) (hh : H ≤ D+1)
    (hq2 : Q ≤ 2*P) (hc : L+B < (P+1)^3) (hqn : Q ≤ N)
    (size : (B+min L Q) * (B+E^2) * H ≤ N^2) :
    |localPair D E P Q N M B H w| ≤ 6 * Real.log 4 * N * Real.log N +
      2 * (H:ℝ)^2 * Real.log (↑(N+H:ℕ)) ^ 2 := by
  have hw' : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a,b⟩ := abs_le.mp (hw i (mem_range.mp hi)); nlinarith
      _ = _ := by simp
  have a := local_budget P Q D E N L B H w hp hq hq2 hc (by omega) hb he hd hr hh hqn hw' size
  have b := flip_error D E P Q N M B L H w hd hp hn (by omega) hl hw
  have c := abs_add_le (localPair D E P Q N M B H w - localPair P Q D E N L B H w) (localPair P Q D E N L B H w)
  rw [sub_add_cancel] at c
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.flip_error
#print axioms TrianglePrimitive.switched_budget
