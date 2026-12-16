import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
theorem half_recip : ∀ n : ℕ, 3 ≤ n → (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0), 1 / (q:ℝ)) ≤ (⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ)) := by
  intro n hn
  classical
  let S := ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0)
  let L := (n:ℝ) ^ (1/4:ℝ)
  let J := ⌊Real.log (n:ℝ) / Real.log 2⌋₊
  have hp : 0 < L := by dsimp [L]; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hex : ∀ q : ℕ, ∃ a k : ℕ, q ∈ S → 2 ≤ a ∧ 2 ≤ k ∧ a^k = q := by
    intro q
    by_cases h : q ∈ S
    · obtain ⟨_,hnp,hne⟩ := Finset.mem_filter.mp h
      obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff q).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
      refine ⟨a,k,fun _ => ⟨ha.two_le, ?_, he⟩⟩
      by_contra! hf
      rw [show k = 1 by omega, pow_one] at he
      exact hnp (he ▸ ha)
    · exact ⟨0,0,fun he => (h he).elim⟩
  choose a k hak using hex
  let f := fun q => (k q,a q)
  let T := Finset.Icc 1 J ×ˢ Finset.range (n+1)
  have sub : S.image f ⊆ T := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hk,he⟩ := hak q hq
    have hqn := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 1 ≤ k q by omega,
      Nat.le_floor ((le_div_iff₀ h2).mpr ?_)⟩, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    · have hh : (2:ℕ)^(k q) ≤ n := (Nat.pow_le_pow_left ha _).trans (he.le.trans hqn)
      have hl := Real.log_le_log (x := (2:ℝ)^(k q)) (y := (n:ℝ)) (by positivity) (by exact_mod_cast hh)
      rw [Real.log_pow] at hl
      exact hl
    · exact (Nat.le_self_pow (by omega : k q ≠ 0) (a q)).trans (he.le.trans hqn)
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro q hq r hr e
    have x := (hak q hq).2.2
    simp only [f, Prod.mk.injEq] at e
    rw [e.1,e.2] at x
    exact x.symm.trans (hak r hr).2.2
  let g (i : ℕ) := 8 / (L + (i:ℝ))
  let w (z : ℕ × ℕ) := g z.2 - g (z.2+1)
  have hw : ∀ z, 0 ≤ w z := by
    intro z
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    linarith
  calc
    _ ≤ ∑ q ∈ S, w (f q) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨ha,hk,he⟩ := hak q hq
      obtain ⟨h0,_,hbig,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      have hq2 := (Finset.mem_Icc.mp h0).1
      have hqa : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hsq : (a q:ℝ)^2 ≤ (q:ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by omega : a q > 0) hk).trans he.le
      have hl : L^2 ≤ (q:ℝ) := by
        apply (pow_le_pow_iff_left₀ (by positivity) hqa.le (by decide : 2 ≠ 0)).mp
        rw [← pow_mul]
        change ((n:ℝ) ^ (1/4:ℝ)) ^ 4 ≤ (q:ℝ)^2
        rw [← Real.rpow_mul_natCast (by positivity), show (1/4:ℝ)*(↑(4:ℕ)) = 1 by norm_num, Real.rpow_one]
        exact_mod_cast hbig.le
      have ha2 : (2:ℝ) ≤ a q := by exact_mod_cast ha
      change 1 / (q:ℝ) ≤ 8 / (L + a q) - 8 / (L + ((a q + 1 : ℕ):ℝ))
      push_cast
      have hd : (L + a q) * (L + ((a q:ℝ)+1)) ≤ 8 * (q:ℝ) := by
        nlinarith [sq_nonneg (L - (a q:ℝ)), mul_nonneg
          (show 0 ≤ L + a q by positivity) (show 0 ≤ L + a q - 1 by linarith)]
      field_simp
      nlinarith
    _ = ∑ z ∈ S.image f, w z := (Finset.sum_image inj).symm
    _ ≤ ∑ z ∈ T, w z := Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hw z)
    _ ≤ _ := by
      rw [Finset.sum_product]
      simp only [w, Finset.sum_range_sub', Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [g, L]
      simp only [Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)
#print axioms half_recip
