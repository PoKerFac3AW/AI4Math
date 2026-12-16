import BlueCount
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section
set_option maxHeartbeats 520000

def primeTail (N m n : ℕ) : ℝ := if N/m<n ∧ n.Prime then 1 else 0

lemma tail_box (N m h i : ℕ) :
    0 ≤ boxW (primeTail N m) h i ∧ boxW (primeTail N m) h i ≤ h ∧
    (i ≤ N/m → boxW (primeTail N m) h i = 0) := by
  unfold boxW win
  rw [← sum_filter]
  refine ⟨sum_nonneg (fun n _ => by unfold primeTail; split <;> norm_num),?_,?_⟩
  · let U := (Icc 1 i).filter fun n => n ≤ i ∧ i < n+h
    have u : U ⊆ Ioc (i-h) i := by
      intro a ha
      simp only [U,mem_filter,mem_Icc,mem_Ioc] at *
      omega
    apply le_trans (b:=∑ _n ∈ U, (1:ℝ))
    · exact sum_le_sum fun n _ => by unfold primeTail; split <;> norm_num
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((card_le_card u).trans (by rw [Nat.card_Ioc]; omega))
  · intro x
    refine sum_eq_zero fun n hn => ?_
    have y := (mem_filter.mp hn).2
    unfold primeTail
    exact ite_eq_right (by omega)

lemma tail_inc (N m h i j : ℕ) (hn : 2 ≤ N) (hm : 2 ≤ m) (lo : N/m < j)
    (ji : j ≤ i) (ij : i ≤ j+2*h) :
    |Real.log i * primeTail N m j - (core 0 j+1)| ≤ 2*m*h/(N:ℝ) := by
  have jp : (0:ℝ) < j := by exact_mod_cast (show 0 < j from Nat.zero_lt_of_lt lo)
  have ip : (0:ℝ) < i := by exact_mod_cast (Nat.zero_lt_of_lt lo).trans_le ji
  have np : (0:ℝ) < N := by positivity
  unfold primeTail core
  by_cases a : j.Prime
  · rw [ite_eq_left ⟨lo,a⟩,ite_eq_left ⟨a,a.pos⟩,vonMangoldt_apply_prime a,sub_add_cancel,mul_one,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log jp (by exact_mod_cast ji)))]
    have x := Real.log_le_sub_one_of_pos (div_pos ip jp)
    rw [Real.log_div ip.ne' jp.ne'] at x
    apply x.trans
    have y : (N:ℝ) ≤ j*m := by exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp lo).le
    have z : (i:ℝ) ≤ j+2*h := by exact_mod_cast ij
    field_simp
    linarith only [mul_le_mul_of_nonneg_right z np.le,mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α:=ℝ) h)]
  · simp [a]; positivity

lemma pt_box_offsets (f : ℕ → ℝ) (i h : ℕ) (hi : h ≤ i) :
    boxW f h i = ∑ d ∈ range h, f (i-d) := by
  symm
  unfold boxW win
  rw [← sum_filter]
  apply sum_bij (fun d _ => i-d)
  · intro d hd; simp only [mem_range,mem_filter,mem_Icc] at *; omega
  · intro d hd e he h; simp only [mem_range] at *; omega
  · intro p hp; refine ⟨i-p,?_,?_⟩ <;> simp only [mem_filter,mem_range,mem_Icc] at * <;> omega
  · intros; rfl

lemma tail_interior (N m h i : ℕ) (hn : 2 ≤ N) (hm : 2 ≤ m) (hh : h^2 ≤ N) (hi : N/m+2*h < i) :
    |Real.log i * haar (primeTail N m) h i - haar (core 0) h i| ≤ 4*m := by
  have bound : 2*h < i := (Nat.le_add_left _ _).trans_lt hi
  have offs (f : ℕ → ℝ) : haar f h i = ∑ d ∈ range h, (f (i-d)-f (i-h-d)) := by
    rw [haar,pt_box_offsets _ _ _ (by omega),pt_box_offsets _ _ _ (by omega),sum_sub_distrib]
  rw [offs,offs,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ range h, (4:ℝ)*m*h/N)
  · refine sum_le_sum fun d hd => ?_
    have := mem_range.mp hd
    have a := abs_le.mp (tail_inc N m h i (i-d) hn hm (by omega) (by omega) (by omega))
    have b := abs_le.mp (tail_inc N m h i (i-h-d) hn hm (by omega) (by omega) (by omega))
    rw [abs_le]
    simp only [div_eq_mul_inv] at a b ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show (h:ℝ)^2 ≤ N by exact_mod_cast hh)
    (Nat.cast_nonneg (α:=ℝ) m)]


lemma tail_power_row (N m h i : ℕ) (hm : 2 ≤ m) (hn : m^2 ≤ N) (hh : h^2 ≤ N) :
    haar (primeTail N m) h i ^ 2 ≤ 8/(Real.log N)^2 * haar (core 0) h i ^ 2 +
      512*(m:ℝ)^2 + (if i ∈ Ioc (N/m) (N/m+2*h) then (h:ℝ)^2 else 0) := by
  have hN : 2 ≤ N := by nlinarith
  have l : (1:ℝ)/2 ≤ Real.log N := log_lower N hN
  have lp : 0 < Real.log N := by linarith
  have e : 0 ≤ 8/(Real.log N)^2 * haar (core 0) h i ^ 2 := by positivity
  obtain ⟨a,b,c⟩ := tail_box N m h i
  obtain ⟨d,f,g⟩ := tail_box N m h (i-h)
  by_cases lo : N/m < i
  · by_cases q : i ≤ N/m+2*h
    · rw [ite_eq_left (mem_Ioc.mpr ⟨lo,q⟩)]
      have v : |haar (primeTail N m) h i| ≤ h := by unfold haar; rw [abs_le]; constructor <;> linarith
      have u := pow_le_pow_left₀ (abs_nonneg _) v 2
      rw [sq_abs] at u
      linarith [sq_nonneg (m:ℝ)]
    rw [ite_eq_right (by simp [q] : i ∉ Ioc (N/m) (N/m+2*h)),add_zero]
    have x : N < i*m := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp lo
    have y : m ≤ i := by
      by_contra! h
      have := Nat.mul_le_mul_right m h.le
      nlinarith
    have z : N ≤ i^2 := x.le.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ y)
    have v := Real.log_le_log (show (0:ℝ) < N by positivity) (show (N:ℝ) ≤ (i:ℝ)^2 by exact_mod_cast z)
    rw [Real.log_pow] at v
    push_cast at v
    have w := pow_le_pow_left₀ (abs_nonneg _) (tail_interior N m h i hN hm hh (by omega)) 2
    rw [sq_abs] at w
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le v 2) (sq_nonneg (haar (primeTail N m) h i)),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 2) (sq_nonneg (m:ℝ)),
      w,sq_nonneg (Real.log i * haar (primeTail N m) h i - 2*haar (core 0) h i)]
  · rw [haar,c (by omega),g (by omega),sub_zero,zero_pow (by decide : 2 ≠ 0)]
    split <;> positivity

theorem prime_tail_energy : ∀ m : ℕ, 2 ≤ m → ∀ C : ℝ, 0 ≤ C → SelbergInput C →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N h : ℕ, m^2 ≤ N → h^2 ≤ N →
      power2 (haar (primeTail N m) h) N ≤ D*N*h := by
  intro m hm C hc s
  obtain ⟨D,hD,en⟩ := BlueCount.core_energy C hc s
  refine ⟨32*D+1024*(m:ℝ)^2+2,by positivity,?_⟩
  intro N h hn hh
  have hN : 2 ≤ N := by nlinarith
  by_cases z : h = 0
  · simp [z,power2,haar]
  have l : 0 < Real.log N := by linarith [log_lower N hN]
  have a : 8/(Real.log N)^2 * power2 (haar (core 0) h) N ≤ 32*D*N*h := by
    apply (mul_le_mul_of_nonneg_left ((power_haar _ _ _).trans
      (mul_le_mul_of_nonneg_left (en N hN h) (by norm_num))) (by positivity : 0 ≤ 8/(Real.log N)^2)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have b : (∑ i ∈ range (N+1), if i ∈ Ioc (N/m) (N/m+2*h) then (h:ℝ)^2 else 0)
      ≤ 2*(N:ℝ)*h := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have x := card_le_card (show (range (N+1)).filter (fun i => i ∈ Ioc (N/m) (N/m+2*h)) ⊆
        Ioc (N/m) (N/m+2*h) from fun i hi => (mem_filter.mp hi).2)
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at x
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x) (sq_nonneg (h:ℝ))).trans
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show (h:ℝ)^2 ≤ N by exact_mod_cast hh)
      (Nat.cast_nonneg (α:=ℝ) h)]
  apply (sum_le_sum (s:=range (N+1)) (fun i _ => tail_power_row N m h i hm hn hh)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  unfold power2 at a
  have w : ((N+1:ℕ):ℝ) ≤ 2*N*h := by
    exact_mod_cast (show N+1 ≤ 2*N*h by nlinarith [show 1 ≤ h by omega])
  linarith only [a,b,mul_le_mul_of_nonneg_right w (sq_nonneg (m:ℝ))]
end
end TriangleSpectrum
#print axioms TriangleSpectrum.prime_tail_energy
