import BlueShiftLambda
open Finset CentralSelberg Filter ArithmeticFunction
namespace BlueShiftSieve
noncomputable section
set_option maxHeartbeats 1400000

def base (p : ℕ) : ℝ := 1/((p:ℝ)-2)
def inc (p : ℕ) : ℝ := base p / p

lemma base_nn (p : ℕ) (hp : 2 < p) : 0 ≤ base p := by
  have : (2:ℝ) < p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (by linarith)

lemma telescoping (H : ℕ) :
    ∏ p ∈ Icc 3 (H+2), (1+inc p) = 2*((H:ℝ)+1)/((H:ℝ)+2) := by
  induction H with
  | zero => norm_num
  | succ H ih =>
    rw [show H.succ+2 = H+2+1 by omega,prod_Icc_succ_top (by omega),ih]
    unfold inc base
    push_cast
    rw [show (H:ℝ)+2+1-2 = (H:ℝ)+1 by ring]
    field_simp
    ring

theorem singular_average (H : ℕ) :
    ∑ k ∈ range H, singular (k+1) ≤ 2*(H:ℝ) := by
  let P := (Icc 3 (H+2))
  let g := fun (t : Finset ℕ) => ∏ p ∈ t, base p
  let d := fun (t : Finset ℕ) => ∏ p ∈ t, p
  have hg (t : Finset ℕ) (ht : t ∈ P.powerset) : 0 ≤ g t :=
    prod_nonneg fun p hp => base_nn p (by have := (mem_Icc.mp (mem_powerset.mp ht hp)).1; omega)
  have hrow (k : ℕ) (hk : k ∈ range H) : singular (k+1) ≤
      ∑ t ∈ P.powerset, if d t ∣ k+1 then g t else 0 := by
    have hkt := mem_range.mp hk
    let S := (k+1).primeFactors.filter (fun p => 2 < p)
    have hs : S ⊆ P := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hu := Nat.le_of_dvd (Nat.succ_pos k) (Nat.mem_primeFactors.mp h1).2.1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hd (t : Finset ℕ) (ht : t ∈ S.powerset) : d t ∣ k+1 :=
      (prod_dvd_prod_of_subset _ _ _ ((mem_powerset.mp ht).trans (filter_subset _ _))).trans
        (Nat.prod_primeFactors_dvd (k+1))
    calc singular (k+1) = ∑ t ∈ S.powerset, g t := prod_one_add S
      _ = ∑ t ∈ S.powerset, if d t ∣ k+1 then g t else 0 :=
        sum_congr rfl fun t ht => (ite_eq_left (hd t ht)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun t ht => mem_powerset.mpr ((mem_powerset.mp ht).trans hs))
        (fun t ht _ => by split;exact hg t ht; exact le_rfl)
  have hcol (t : Finset ℕ) (ht : t ∈ P.powerset) :
      (∑ k ∈ range H, if d t ∣ k+1 then g t else 0) ≤ (H:ℝ)*∏ p ∈ t, inc p := by
    rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (hg t ht)).trans ?_
    unfold inc d g
    rw [prod_div_distrib,Nat.cast_prod]
    exact le_of_eq (by ring)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hcol).trans ?_
  rw [← mul_sum, ← prod_one_add]
  unfold P
  rw [telescoping,mul_comm 2 (H:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (H:ℝ)+2)]
  linarith

theorem average :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, H ≤ N →
      ∑ k ∈ range H, ∑ n ∈ Ico N (N+N), vonMangoldt n * vonMangoldt (n+(k+1))
      ≤ 32936*(N:ℝ)*H := by
  filter_upwards [shifted_lambda] with N hn
  intro H hH
  have hu (k : ℕ) (hk : k ∈ range H) := hn (k+1) (by omega)
    (by have := mem_range.mp hk; omega)
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  convert mul_le_mul_of_nonneg_left (singular_average H) (by positivity : 0 ≤ 16468*(N:ℝ)) using 1
  ring

#print axioms singular_average
#print axioms average
end
end BlueShiftSieve

