import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem centerWeight (logs : ∀ n : ℕ, 2 ≤ n → let y := Real.sqrt ((n^2+2*n:ℕ):ℝ); 0 < Real.log (n:ℝ) ∧ 0 < Real.log y ∧ 0 ≤ 1 / Real.log (n:ℝ) - 1 / Real.log y ∧ (2 * (n:ℝ)) * (2 * Real.log y) * (1 / Real.log (n:ℝ) - 1 / Real.log y) ≤ 4 / Real.log (n:ℝ)) : ∀ n : ℕ, 2 ≤ n → ∀ S U : Finset ℕ, S ⊆ Finset.Ioc (n^2) (n^2+2*n) → (∀ q ∈ U, Nat.Prime q) →
    let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
    let a (q : ℕ) : ℝ := ((S.filter (fun m => q ∣ m)).card : ℝ)
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log y)) ≤
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log (n:ℝ))) + 4 / Real.log (n:ℝ) := by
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
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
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
theorem centerGlue (richert_center_cofactor_switch : ∀ n q : ℕ, 2 ≤ n → q.Prime → q ≤ n → n ≤ q^4 → (((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4)).filter (fun m => q ∣ m)).card = ((Finset.Ioc (n^2/q) ((n^2+2*n)/q)).filter (fun t => n ≤ t.minFac ^ 4)).card)
    (richert_center_log_weight_stability : ∀ n : ℕ, 2 ≤ n → ∀ S U : Finset ℕ, S ⊆ Finset.Ioc (n^2) (n^2+2*n) → (∀ q ∈ U, Nat.Prime q) →
    let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
    let a (q : ℕ) : ℝ := ((S.filter (fun m => q ∣ m)).card : ℝ)
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log y)) ≤
    (∑ q ∈ U, (a q - S.card / (q:ℝ)) * (1 - Real.log q / Real.log (n:ℝ))) + 4 / Real.log (n:ℝ))
    (richert_center_rough_cofactor_average : ∃ N : ℕ, ∀ n ≥ N, let S := ((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4)); let U := ((Finset.Icc 1 (n^2+2*n)).filter (fun q : ℕ => q.Prime ∧ (q:ℝ) < Real.sqrt ((n^2+2*n:ℕ):ℝ))).filter (fun q => n ≤ q^4); (∑ q ∈ U, ((((Finset.Ioc (n^2/q) ((n^2+2*n)/q)).filter (fun t => n ≤ t.minFac ^ 4)).card:ℝ) - S.card / (q:ℝ)) * (1 - Real.log q / Real.log (n:ℝ))) ≤ ((9/50:ℝ)*n-4)/Real.log n) : (by
  classical
  exact
    let M (n : ℕ) : ℕ := n ^ 2 + 2 * n
    let y (n : ℕ) := Real.sqrt (M n : ℝ)
    let S (n : ℕ) : Finset ℕ := (Finset.Ioc (n ^ 2) (M n)).filter (fun m => n ≤ m.minFac ^ 4)
    let Q (n : ℕ) : Finset ℕ := (Finset.Icc 1 (M n)).filter (fun (q : ℕ) => q.Prime ∧ (q : ℝ) < y n)
    let w (n q : ℕ) := (1 : ℝ) - Real.log q / Real.log (y n)
    let T (n : ℕ) := (Q n).filter fun q => n ≤ q^4
    let a (n q : ℕ) : ℝ := ((S n).filter fun m => q ∣ m).card
    ∃ B : ℕ, ∀ n ≥ B,
      (∑ q ∈ T n, (a n q - (S n).card / (q:ℝ)) * w n q) ≤ (9/50:ℝ)*n/Real.log n) := by
  obtain ⟨N,hN⟩ := richert_center_rough_cofactor_average
  refine ⟨max 2 N, ?_⟩
  intro n hn
  have hn2 := (le_max_left 2 N).trans hn
  let S := ((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4))
  let U := ((Finset.Icc 1 (n^2+2*n)).filter (fun q : ℕ => q.Prime ∧ (q:ℝ) < Real.sqrt ((n^2+2*n:ℕ):ℝ))).filter (fun q => n ≤ q^4)
  have hu : ∀ q ∈ U, Nat.Prime q := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
  have ht := richert_center_log_weight_stability n hn2 S U (Finset.filter_subset _ _) hu
  refine ht.trans ?_
  have he : (∑ q ∈ U, (((S.filter (fun m => q ∣ m)).card : ℝ) - S.card / (q:ℝ)) *
      (1 - Real.log q / Real.log (n:ℝ))) =
      ∑ q ∈ U, ((((Finset.Ioc (n^2/q) ((n^2+2*n)/q)).filter (fun t => n ≤ t.minFac ^ 4)).card:ℝ) - S.card / (q:ℝ)) * (1 - Real.log q / Real.log (n:ℝ)) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq',hr⟩ := Finset.mem_filter.mp hq
    have hlt := (Finset.mem_filter.mp hq').2.2
    have hs := (Real.lt_sqrt (by positivity : 0 ≤ (q:ℝ))).mp hlt
    have hsq : q^2 < n^2+2*n := by exact_mod_cast hs
    have hqn : q ≤ n := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left (show n+1 ≤ q by omega) 2]
    dsimp only [S]
    rw [richert_center_cofactor_switch n q hn2 (hu q hq) hqn hr]
  dsimp only
  rw [he]
  refine (add_le_add_left (hN n ((le_max_right _ _).trans hn)) _).trans ?_
  exact le_of_eq (by ring)
#print axioms centerGlue
