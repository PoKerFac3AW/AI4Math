import TriangleSharpReduction
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def primeW (R a : ℕ) := core R a + 1
def linearPart (R M : ℕ) := 2*(∑ a ∈ Ioc 0 (M-1), core R a) + ((M-1:ℕ):ℝ)

theorem line_split (R M : ℕ) : line (primeW R) M = line (core R) M + linearPart R M := by
  have rev : ∑ a ∈ Ioc 0 (M-1), core R (M-a) = ∑ a ∈ Ioc 0 (M-1), core R a := by
    apply sum_bij (fun a _ => M-a)
    · intro a ha; simp only [mem_Ioc] at *; omega
    · intro a ha b hb h; simp only [mem_Ioc] at *; omega
    · intro a ha; refine ⟨M-a,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
    · intros; rfl
  unfold line primeW linearPart
  simp only [add_mul,mul_add,mul_one,one_mul,sum_add_distrib,rev,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  ring

theorem linear_gap (R M U T : ℕ) (hm : 1 ≤ M) (hu : M ≤ U) (ht : U ≤ T) :
    |linearPart R U - linearPart R M| ≤ 3*(U-M:ℕ)*(1+Real.log T) := by
  have l := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
  have b : |∑ a ∈ Ioc (M-1) (U-1), core R a| ≤ ((U-M:ℕ):ℝ)*(1+Real.log T) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _a ∈ Ioc (M-1) (U-1), (1+Real.log T) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
        have v : vonMangoldt a ≤ Real.log T := vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast (show a ≤ T by omega)))
        have u : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
        unfold core; split <;> rw [abs_le] <;> constructor <;> linarith
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show U-1-(M-1)=U-M by omega]
  unfold linearPart
  rw [← sum_Ioc_consecutive (core R) (Nat.zero_le (M-1)) (show M-1 ≤ U-1 by omega)]
  have e : ((U-1:ℕ):ℝ) = ((M-1:ℕ):ℝ)+((U-M:ℕ):ℝ) := by exact_mod_cast (show U-1=M-1+(U-M) by omega)
  rw [e,abs_le]
  obtain ⟨a,c⟩ := abs_le.mp b
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (U-M)]

def primeFar (R M G : ℕ) (F : Finset (ℕ × ℕ)) :=
  ∑ a ∈ Ioc 0 (M-1) \ covered M G F, primeW R a * primeW R (M-a)

theorem prime_near (N R M G : ℕ) (F : Finset (ℕ × ℕ)) (hf : ∀ s ∈ F, 0 < s.1+s.2)
    (hn : 1 ≤ N) (hm : M ≤ N) :
    |line (primeW R) M - primeFar R M G F| ≤ ((F.card*(2*G+1):ℕ):ℝ)*(1+Real.log N)^2 := by
  have sub : covered M G F ⊆ Ioc 0 (M-1) := by
    intro a ha
    obtain ⟨s,_,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp h).1
  have bound (a : ℕ) (ha : 0 < a) (hb : a ≤ N) : |primeW R a| ≤ 1+Real.log N := by
    have v : vonMangoldt a ≤ Real.log N := vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb))
    have u : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
    unfold primeW core; split <;> rw [abs_le] <;> constructor <;> linarith
  unfold line primeFar
  rw [← sum_sdiff sub,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ covered M G F, (1+Real.log N)^2 := by
      refine sum_le_sum fun a ha => ?_
      have := mem_Ioc.mp (sub ha)
      rw [abs_mul,sq]
      exact mul_le_mul (bound a this.1 (by omega)) (bound _ (by omega) (by omega)) (abs_nonneg _) ((abs_nonneg _).trans (bound a this.1 (by omega)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast covered_card M G F hf) (sq_nonneg _)
end
end TriangleSharp
#print axioms TriangleSharp.linear_gap
#print axioms TriangleSharp.prime_near

