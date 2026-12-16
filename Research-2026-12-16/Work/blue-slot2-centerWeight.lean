import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem centerWeight : ∀ n : ℕ, 2 ≤ n → ∀ S U : Finset ℕ, S ⊆ Finset.Ioc (n^2) (n^2+2*n) → (∀ q ∈ U, Nat.Prime q) →
    let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
    let a (q : ℕ) : ℝ := ((S.filter (fun m => q ∣ m)).card : ℝ)
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log y)) ≤
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log (n:ℝ))) + 4 / Real.log (n:ℝ) := by
  have logs : ∀ n : ℕ, 2 ≤ n →
      let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
      0 < Real.log (n:ℝ) ∧ 0 < Real.log y ∧
      0 ≤ 1 / Real.log (n:ℝ) - 1 / Real.log y ∧
      (2 * (n:ℝ)) * (2 * Real.log y) * (1 / Real.log (n:ℝ) - 1 / Real.log y) ≤
        4 / Real.log (n:ℝ) := by
    intro n hn y
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm : 0 < y := by unfold y; positivity
    have hb : 1 < (n:ℝ) := by exact_mod_cast hn
    have hs : y ≤ (n:ℝ)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      push_cast
      nlinarith
    have hny : (n:ℝ) ≤ y := by
      apply Real.le_sqrt_of_sq_le
      push_cast
      nlinarith
    have hln := Real.log_pos hb
    have hly := Real.log_pos (hb.trans_le hny)
    refine ⟨hln,hly,sub_nonneg.mpr (one_div_le_one_div_of_le hln (Real.log_le_log hp hny)),?_⟩
    have he : Real.log y - Real.log (n:ℝ) ≤ 1/(n:ℝ) := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hm hp)).trans ?_
      rw [sub_le_iff_le_add]
      field_simp
      linarith
    have he' := (le_div_iff₀ hp).mp he
    field_simp
    linarith only [he']
  intro n hn S U hS hU y a
  obtain ⟨hnl,hyl,hD,hE⟩ := logs n hn
  let D := 1 / Real.log (n:ℝ) - 1 / Real.log y
  have row (m : ℕ) (hm : m ∈ S) :
      (∑ q ∈ U, if q ∣ m then Real.log q else 0) ≤ 2 * Real.log y := by
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp (hS hm)
    have h0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) l
    rw [← Finset.sum_filter]
    calc
      _ = ∑ q ∈ U.filter (fun q => q ∣ m), ArithmeticFunction.vonMangoldt q := by
        apply Finset.sum_congr rfl
        intro q hq
        exact (ArithmeticFunction.vonMangoldt_apply_prime (hU q (Finset.mem_filter.mp hq).1)).symm
      _ ≤ ∑ q ∈ m.divisors, ArithmeticFunction.vonMangoldt q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2,h0.ne'⟩
        · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log m := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (y^2) := by
        apply Real.log_le_log (by positivity)
        dsimp [y]
        rw [Real.sq_sqrt (by positivity)]
        exact_mod_cast u
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hcard : (S.card:ℝ) ≤ 2 * (n:ℝ) := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Ioc, show n^2+2*n-n^2 = 2*n by omega] at h
    exact_mod_cast h
  have mass : ∑ q ∈ U, a q * Real.log q ≤ 2 * (n:ℝ) * (2 * Real.log y) := by
    calc
      _ = ∑ q ∈ U, ∑ m ∈ S, if q ∣ m then Real.log q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [Finset.sum_comm]
        have h := Finset.sum_le_card_nsmul S _ _ row
        rw [nsmul_eq_mul] at h
        exact h.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have htail := (mul_le_mul_of_nonneg_right mass hD).trans hE
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib] 
  rw [Finset.sum_mul] at htail
  refine (Finset.sum_le_sum ?_).trans htail
  intro q hq
  have hq0 := Real.log_natCast_nonneg q
  have hpos : 0 ≤ (S.card / (q:ℝ)) * Real.log q * D :=
    mul_nonneg (mul_nonneg (by positivity) hq0) hD
  dsimp [D] at hpos
  dsimp [y] at hpos ⊢
  simp only [div_eq_mul_inv] at hpos ⊢
  linarith only [hpos]
#print axioms centerWeight
