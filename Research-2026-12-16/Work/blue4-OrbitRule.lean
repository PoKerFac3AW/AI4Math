import Mathlib
namespace BlueOrbit
theorem p1110_blue_orbit_rule : (
    let relax := fun (n : ℕ) (v : ℕ → ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) v
      (fun _ prev y => min (v y) (2 + prev ((25*y+40) % 3^n)))
    let U := fun (h : ℕ → ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun n v y => if y % 3 = 0 then v (y/3)
        else if y % 3 = 1 then 1 + relax n v (h n) ((5*(y/3)) % 3^n)
        else 2 + relax n v (h n) ((25*(y/3)+15) % 3^n))
    let B := fun (h : ℕ → ℕ) (n : ℕ) => relax n (U h n) (h n)
    let Rule := fun (u b : ℕ → ℕ → ℕ) =>
      (∀ y, u 0 y = 0) ∧
      (∀ n y, b n y ≤ u n y ∧ (u n y ≤ b n y ∨ 2 + b n ((25*y+40) % 3^n) ≤ b n y)) ∧
      (∀ n y, u (n+1) y = if y % 3 = 0 then u n (y/3)
        else if y % 3 = 1 then 1 + b n ((5*(y/3)) % 3^n)
        else 2 + b n ((25*(y/3)+15) % 3^n))
    ∀ h : ℕ → ℕ, Rule (U h) (B h)) := by
    intro relax U B Rule h
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro n y
    have mono (v : ℕ → ℕ) (k x : ℕ) : relax n v (k+1) x ≤ relax n v k x := by
      induction k generalizing x with
      | zero => exact Nat.min_le_left _ _
      | succ k ih =>
        change min (v x) (2 + relax n v (k+1) ((25*x+40) % 3^n)) ≤ min (v x) (2 + relax n v k ((25*x+40) % 3^n))
        have hdec := ih ((25*x+40) % 3^n)
        omega
    change relax n (U h n) (h n) y ≤ U h n y ∧
      (U h n y ≤ relax n (U h n) (h n) y ∨
        2 + relax n (U h n) (h n) ((25*y+40) % 3^n) ≤ relax n (U h n) (h n) y)
    generalize h n = k
    cases k with
    | zero => exact ⟨Nat.le_refl _, Or.inl (Nat.le_refl _)⟩
    | succ k =>
      refine ⟨Nat.min_le_left _ _, ?_⟩
      let z := (25*y+40) % 3^n
      change U h n y ≤ min (U h n y) (2 + relax n (U h n) k z) ∨
        2 + relax n (U h n) (k+1) z ≤ min (U h n y) (2 + relax n (U h n) k z)
      have hm := mono (U h n) k z
      omega
theorem p1110_blue_orbit_balance : (
    let Rule := fun (u b : ℕ → ℕ → ℕ) =>
      (∀ y, u 0 y = 0) ∧
      (∀ n y, b n y ≤ u n y ∧ (u n y ≤ b n y ∨ 2 + b n ((25*y+40) % 3^n) ≤ b n y)) ∧
      (∀ n y, u (n+1) y = if y % 3 = 0 then u n (y/3)
        else if y % 3 = 1 then 1 + b n ((5*(y/3)) % 3^n)
        else 2 + b n ((25*(y/3)+15) % 3^n))
    let G := fun (u b : ℕ → ℕ → ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun n g => 3*g + 2*(∑ y : Fin (3^n), (u n y.val - b n y.val)))
    ∀ u b : ℕ → ℕ → ℕ, Rule u b → ∀ n : ℕ, G u b n + (∑ i : Fin (3^n), u n i.val) = n * 3^n) := by
    intro Rule G u b hu
    have aff (n a d : ℕ) (ha : Nat.Coprime 3 a) :
        (∑ i : Fin (3^n), b n ((a*i.val+d) % (3^n))) = ∑ i : Fin (3^n), b n i.val := by
      let f : Fin (3^n) → Fin (3^n) := fun i => ⟨(a*i.val+d) % (3^n), Nat.mod_lt _ (by positivity)⟩
      have inj : Function.Injective f := by
        intro i j hij
        have hm : a*i.val+d ≡ a*j.val+d [MOD 3^n] := congrArg Fin.val hij
        have h' := Nat.ModEq.cancel_left_of_coprime (ha.pow_left n) (hm.add_right_cancel' d)
        exact Fin.ext (h'.eq_of_lt_of_lt i.isLt j.isLt)
      exact Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj))
        _ (fun i => b n i.val) (fun _ => rfl)
    intro n
    induction n with
    | zero =>
      change 0 + (∑ i : Fin (3^0), u 0 i.val) = 0 * 3^0
      simp [hu.1]
    | succ n ih =>
      have step : (∑ i : Fin (3^(n+1)), u (n+1) i.val) =
          (∑ i : Fin (3^n), u n i.val) + 2*(∑ i : Fin (3^n), b n i.val) + 3*3^n := by
        rw [pow_succ]
        let E : Fin (3^n) × Fin 3 ≃ Fin (3^n * 3) :=
          { toFun := fun p => ⟨p.1.val * 3 + p.2.val, by omega⟩
            invFun := fun i => (⟨i.val/3, by omega⟩, ⟨i.val % 3, by omega⟩)
            left_inv := by intro p; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
            right_inv := by intro i; apply Fin.ext; dsimp; omega }
        rw [← Equiv.sum_comp E (fun i => u (n+1) i.val), Fintype.sum_prod_type]
        have row (i : Fin (3^n)) :
            (∑ j : Fin 3, u (n+1) (E (i,j)).val) =
            u n i.val + (1 + b n ((5*i.val) % 3^n)) + (2 + b n ((25*i.val+15) % 3^n)) := by
          rw [Fin.sum_univ_three]
          change u (n+1) (i.val*3+0) + u (n+1) (i.val*3+1) + u (n+1) (i.val*3+2) = _
          rw [hu.2.2, hu.2.2, hu.2.2]
          rw [show (i.val*3+0) % 3=0 by omega, show (i.val*3+1) % 3=1 by omega, show (i.val*3+2) % 3=2 by omega,
              show (i.val*3+0)/3=i.val by omega, show (i.val*3+1)/3=i.val by omega, show (i.val*3+2)/3=i.val by omega]
          simp
        simp_rw [row, Finset.sum_add_distrib]
        rw [aff n 25 15 (by decide)]
        have h5 := aff n 5 0 (by decide)
        simp only [Nat.add_zero] at h5
        rw [h5]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have sub : (∑ i : Fin (3^n), (u n i.val - b n i.val)) + (∑ i : Fin (3^n), b n i.val) =
          ∑ i : Fin (3^n), u n i.val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hu.2.1 n i.val).1
      change 3 * G u b n + 2 * (∑ i : Fin (3^n), (u n i.val - b n i.val)) +
        (∑ i : Fin (3^(n+1)), u (n+1) i.val) = (n+1)*3^(n+1)
      rw [step, pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
      omega

end BlueOrbit
