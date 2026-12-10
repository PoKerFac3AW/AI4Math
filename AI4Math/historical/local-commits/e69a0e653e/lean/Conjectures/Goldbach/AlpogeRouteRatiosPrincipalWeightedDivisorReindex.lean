import Mathlib

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalWeightedDivisorReindex : (∀ (a f : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ f n) →
      Summable (fun d : ℕ => a d/(d : ℝ)) →
      (∀ d : ℕ, 1 ≤ d →
        Summable (fun k : ℕ => f (d*(k+1))) ∧
          (∑' k : ℕ, f (d*(k+1))) ≤ B/(d : ℝ)) →
      Summable (fun n : ℕ => f n * ∑ d ∈ n.divisors, a d) ∧
      (∑' n : ℕ, f n * ∑ d ∈ n.divisors, a d) =
        ∑' d : ℕ, a (d+1) * (∑' k : ℕ, f ((d+1)*(k+1)))) := by
  classical
  intro a f B hB ha hf hd hrows
  let w : ℕ × ℕ → ℝ := fun p => a (p.1 + 1) * f ((p.1 + 1) * (p.2 + 1))
  have hrow (d : ℕ) : Summable (fun k : ℕ => w (d,k)) := by
    change Summable (fun k : ℕ => a (d+1) * f ((d+1)*(k+1)))
    exact
    ((hrows (d+1) (by omega)).1).mul_left (a (d+1))
  have hrowSum (d : ℕ) : (∑' k : ℕ, w (d,k)) =
      a (d+1) * (∑' k : ℕ, f ((d+1)*(k+1))) := by
    change (∑' k : ℕ, a (d+1) * f ((d+1)*(k+1))) = _
    rw [tsum_mul_left]
  have hmajor : Summable (fun d : ℕ => B * (a (d+1) / ((d+1 : ℕ) : ℝ))) :=
    ((summable_nat_add_iff 1).2 hd).mul_left B
  have hsum : Summable w := by
    have hw : ∀ p, 0 ≤ w p := fun p => mul_nonneg (ha (p.1+1)) (hf ((p.1+1)*(p.2+1)))
    apply (summable_prod_of_nonneg hw).2
    refine ⟨hrow, hmajor.of_nonneg_of_le (fun d => tsum_nonneg fun k => mul_nonneg (ha _) (hf _)) ?_⟩
    intro d
    rw [hrowSum]
    calc
      _ ≤ a (d+1) * (B / ((d+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hrows (d+1) (by omega)).2 (ha _)
      _ = _ := by ring
  let e : (ℕ × ℕ) ≃ (Σ n : ℕ, {d : ℕ // d ∈ n.divisors}) :=
    { toFun := fun p =>
        ⟨(p.1+1)*(p.2+1), ⟨p.1+1, Nat.mem_divisors.mpr
          ⟨⟨p.2+1, rfl⟩, by positivity⟩⟩⟩
      invFun := fun p => (p.2.val-1, p.1/p.2.val-1)
      left_inv := by
        rintro ⟨d,k⟩
        change (d+1-1, (d+1)*(k+1)/(d+1)-1) = (d,k)
        rw [Nat.mul_div_cancel_left _ (by omega)]
        simp
      right_inv := by
        rintro ⟨n,d⟩
        obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp d.property
        have hmul := Nat.mul_div_cancel' hdvd
        have hdpos : 0 < d.val := by
          by_contra! hh
          have hz : d.val = 0 := by omega
          simpa [hz, hn] using hmul.symm
        have hqpos : 0 < n / d.val := by
          apply Nat.pos_of_ne_zero
          intro hz
          exact hn (by simpa [hz] using hmul.symm)
        have hd1 : d.val-1+1 = d.val := by omega
        have hq1 : n / d.val - 1 + 1 = n / d.val := Nat.sub_add_cancel hqpos
        apply Sigma.subtype_ext
        · dsimp only
          rw [hd1, hq1, hmul]
        · exact hd1
      }
  let u : (Σ n : ℕ, {d : ℕ // d ∈ n.divisors}) → ℝ := fun p => f p.1 * a p.2.val
  have he : u ∘ e = w := by
    funext p
    change f ((p.1+1)*(p.2+1)) * a (p.1+1) = a (p.1+1) * f ((p.1+1)*(p.2+1))
    exact mul_comm _ _
  have hu : Summable u := e.summable_iff.mp (by rw [he]; exact hsum)
  have hcollapse (n : ℕ) :
      (∑' d : {d : ℕ // d ∈ n.divisors}, u ⟨n,d⟩) =
        f n * ∑ d ∈ n.divisors, a d := by
    simp only [u, tsum_mul_left, Finset.tsum_subtype]
  have hupos : ∀ p, 0 ≤ u p := fun p => mul_nonneg (hf p.1) (ha p.2.val)
  have hfibers := (summable_sigma_of_nonneg hupos).1 hu
  constructor
  · simpa only [hcollapse] using hfibers.2
  · calc
      _ = ∑' n, ∑' d : {d : ℕ // d ∈ n.divisors}, u ⟨n,d⟩ := by simp only [hcollapse]
      _ = ∑' p, u p := (hu.tsum_sigma' hfibers.1).symm
      _ = ∑' p, u (e p) := (e.tsum_eq u).symm
      _ = ∑' p, w p := tsum_congr (congrFun he)
      _ = _ := by rw [hsum.tsum_prod' hrow]; simp only [hrowSum]




