import TriangleSharpTransfer
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def zone (M G : ℕ) (s : ℕ × ℕ) := (Ioc 0 (M-1)).filter fun a =>
  s.1*(M-a) ≤ s.2*a + G ∧ s.2*a ≤ s.1*(M-a) + G

theorem zone_card (M G : ℕ) (s : ℕ × ℕ) (hs : 0 < s.1 + s.2) : (zone M G s).card ≤ 2*G+1 := by
  let f := fun a => s.1*(M-a)+G-s.2*a
  have facts (a : ℕ) (ha : a ∈ zone M G s) : f a ≤ 2*G ∧ f a + (s.1+s.2)*a = s.1*M+G := by
    obtain ⟨h,u,v⟩ := mem_filter.mp ha
    have l := mem_Ioc.mp h
    have e : s.1*(M-a)+s.1*a=s.1*M := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    unfold f; rw [add_mul]; omega
  have sub : Set.MapsTo f (zone M G s) (range (2*G+1)) := fun a ha => mem_range.mpr (Nat.lt_succ_of_le (facts a ha).1)
  have inj : Set.InjOn f (zone M G s) := by
    intro a ha b hb e
    have x := (facts a ha).2
    rw [e] at x
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel (x.trans (facts b hb).2.symm))
  simpa using card_le_card_of_injOn f sub inj

def covered (M G : ℕ) (F : Finset (ℕ × ℕ)) := F.biUnion (zone M G)

theorem covered_card (M G : ℕ) (F : Finset (ℕ × ℕ)) (hf : ∀ s ∈ F, 0 < s.1+s.2) :
    (covered M G F).card ≤ F.card*(2*G+1) := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=F) (fun s hs => zone_card M G s (hf s hs))

def farLine (R M G : ℕ) (F : Finset (ℕ × ℕ)) :=
  ∑ a ∈ Ioc 0 (M-1) \ covered M G F, core R a * core R (M-a)

theorem near_loss (N R M G : ℕ) (F : Finset (ℕ × ℕ)) (hf : ∀ s ∈ F, 0 < s.1+s.2)
    (hn : 1 ≤ N) (hm : M ≤ N) :
    |line (core R) M - farLine R M G F| ≤ ((F.card*(2*G+1):ℕ):ℝ)*(1+Real.log N)^2 := by
  have sub : covered M G F ⊆ Ioc 0 (M-1) := by
    intro a ha
    obtain ⟨s,_,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp h).1
  have bound (a : ℕ) (ha : 0 < a) (hb : a ≤ N) : |core R a| ≤ 1+Real.log N := by
    have v : vonMangoldt a ≤ Real.log N := vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb))
    have u : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
    unfold core; split <;> rw [abs_le] <;> constructor <;> linarith
  unfold line farLine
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
#print axioms TriangleSharp.near_loss

