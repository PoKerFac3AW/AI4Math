import TriangleCoprime
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

-- Finite floor expansion inspired by PaperLib/NumberTheory/ArithmeticFunction/RamanujanSum.lean.
def unitMask (n x : ℕ) : ℝ := if n.Coprime x then 1 else 0

theorem floor_expansion (n x : ℕ) (hn : 0 < n) :
    (∑ i ∈ range x, unitMask n (i+1)) =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * ((x/d : ℕ):ℝ) := by
  unfold unitMask
  simp_rw [← mob n _ n hn le_rfl]
  rw [sum_comm]
  have he : n.divisors = (Icc 1 n).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ n
  · simp only [hd,true_and,ite_true,← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]
  · simp [hd]

theorem floor_error (x h d : ℕ) (hd : 0 < d) :
    (h/d:ℕ) ≤ (x+h)/d - x/d ∧ (x+h)/d - x/d ≤ h/d + 1 := by
  rw [Nat.add_div hd]
  split <;> simp [Nat.add_assoc]

theorem block (n a h : ℕ) (hn : 0 < n) :
    (∑ i ∈ range h, unitMask n (a+i+1)) =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * ((((a+h)/d - a/d):ℕ):ℝ) := by
  have ht := sum_range_add (fun i => unitMask n (i+1)) a h
  rw [floor_expansion n _ hn,floor_expansion n _ hn] at ht
  rw [← sub_eq_iff_eq_add' |>.mpr ht, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a h)),mul_sub]

theorem paired (n a b h : ℕ) (hn : 0 < n) :
    |∑ i ∈ range h, (unitMask n (a+i+1) - unitMask n (b+i+1))| ≤ (n.divisors.card : ℝ) := by
  rw [sum_sub_distrib,block n a h hn,block n b h hn,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hp := Nat.pos_of_mem_divisors hd
      obtain ⟨ha,ha'⟩ := floor_error a h d hp
      obtain ⟨hb,hb'⟩ := floor_error b h d hp
      have hab : (((a+h)/d - a/d:ℕ):ℝ) ≤ (((b+h)/d - b/d:ℕ):ℝ) + 1 := by
        exact_mod_cast (show (a+h)/d - a/d ≤ (b+h)/d - b/d + 1 by omega)
      have hba : (((b+h)/d - b/d:ℕ):ℝ) ≤ (((a+h)/d - a/d:ℕ):ℝ) + 1 := by
        exact_mod_cast (show (b+h)/d - b/d ≤ (a+h)/d - a/d + 1 by omega)
      rcases moebius_eq_or d with he|he|he <;> simp only [he,Int.cast_zero,Int.cast_one,
        Int.cast_neg,abs_le] <;> constructor <;> linarith
    _ = _ := by simp
def oddMask (n N i : ℕ) := unitMask n (N+i+1) - unitMask n (N-(i+1))

theorem reflected (n N h : ℕ) (hn : 0 < n) (hh : h < N) :
    |∑ i ∈ range h, oddMask n N i| ≤ (n.divisors.card:ℝ) := by
  have he : (∑ i ∈ range h, unitMask n (N-(i+1))) =
      ∑ i ∈ range h, unitMask n (N-h-1+i+1) := by
    rw [← sum_range_reflect (fun i => unitMask n (N-(i+1))) h]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1; omega
  unfold oddMask
  rw [sum_sub_distrib,he,← sum_sub_distrib]
  exact paired n N (N-h-1) h hn

def variation (w : ℕ → ℝ) (h : ℕ) :=
  |w (h-1)| + ∑ i ∈ range (h-1), |w (i+1) - w i|

theorem weighted (n N h : ℕ) (hn : 0 < n) (hh : h < N) (w : ℕ → ℝ) :
    |∑ i ∈ range h, w i * oddMask n N i| ≤ variation w h * n.divisors.card := by
  have eq := sum_range_by_parts w (oddMask n N) h
  simp only [smul_eq_mul] at eq
  rw [eq,variation,add_mul,sum_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (reflected n N h hn hh) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (reflected n N (i+1) hn (by omega)) (abs_nonneg _)

-- Direct double count, instead of the hyperbola in lixiang90/AnalyticNumberTheory-Lean,
-- RiemannZeta/DivisorPowerTails.lean, sum_divisors_card_le_log.
theorem divisor_total (B : ℕ) :
    (∑ n ∈ Icc 1 B, (n.divisors.card:ℝ)) ≤ (B:ℝ) * (1+Real.log B) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 B) : n.divisors = (Icc 1 B).filter (· ∣ n) := by
    obtain ⟨hn,hb⟩ := mem_Icc.mp hn
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1).trans hb⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  have hh := harmonic_le_one_add_log B
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B))
  calc
    _ = ∑ n ∈ Icc 1 B, ∑ d ∈ Icc 1 B, if d ∣ n then (1:ℝ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [he n hn,← sum_filter]; simp
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv]
      have hc : ((Icc 1 B).filter fun n => d ∣ n).card ≤ B/d := by
        rw [← Nat.card_multiples']
        apply card_le_card
        intro n hn
        simp only [mem_filter,mem_Icc,mem_range] at *
        exact ⟨by omega,by omega,hn.2⟩
      rw [le_div_iff₀ (Nat.cast_pos.mpr (mem_Icc.mp hd).1)]
      exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self B d)

def remainder (P n m : ℕ) : ℝ :=
  if n.Coprime m then mass P n * (mass P m - 1) else 0

theorem peel (P n X : ℕ) (hn : n ≤ X) :
    clean P n (X-n) - remainder P n (X-n) = mass P n * unitMask n X := by
  have he : n.Coprime (X-n) ↔ n.Coprime X := by
    rw [← Nat.coprime_add_self_right (m := n) (n := X-n),Nat.sub_add_cancel hn]
  unfold clean remainder unitMask
  simp only [he]
  split <;> ring

theorem signed_peel (P B N h : ℕ) (hb : 1 ≤ B) (hs : B+h ≤ N) (w : ℕ → ℝ) :
    |∑ n ∈ Icc 1 B, ∑ i ∈ range h, w i *
      ((clean P n (N+i+1-n) - clean P n (N-(i+1)-n)) -
       (remainder P n (N+i+1-n) - remainder P n (N-(i+1)-n)))| ≤
    (Real.log B * variation w h) * ((B:ℝ) * (1+Real.log B)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  have hv : 0 ≤ variation w h := by unfold variation; positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (divisor_total B) (mul_nonneg hl hv))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hm : |mass P n| ≤ Real.log B := by
    have he : mass P n = slice P n 1 := by simp [mass,slice]
    rw [he]; unfold slice
    rw [← sum_filter,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    apply le_trans _ (Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < n) (by exact_mod_cast h2))
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp (mem_filter.mp ha).1).1).1,by omega⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul hm (weighted n N h h1 (by omega) w) (abs_nonneg _) hl)
  rw [← abs_mul,mul_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold oddMask
  have ha := peel P n (N+i+1) (by omega)
  have hc := peel P n (N-(i+1)) (by omega)
  rw [mul_left_comm (mass P n),mul_sub (mass P n),← ha,← hc]
  ring

end
end TrianglePrimitive
#print axioms TrianglePrimitive.paired
#print axioms TrianglePrimitive.weighted
#print axioms TrianglePrimitive.divisor_total
#print axioms TrianglePrimitive.signed_peel
