import RoughFifthShortReindex

open Finset

namespace RoughFifthSwitch

/-- Between N/3 and 2N/3, a composite reflection of a prime is
automatically coprime to N. -/
theorem composite_reflection_coprime {N n : ℕ}
    (hLo : N < 3*n) (hHi : 3*n < 2*N) (hn : ¬n.Prime) (hp : (N-n).Prime) :
    n.Coprime N := by
  let p := N-n
  let g := n.gcd N
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgp : g ∣ p := Nat.dvd_sub (Nat.gcd_dvd_right _ _) hgn
  rcases (Nat.dvd_prime hp).mp hgp with hg | hg
  · exact hg
  · rw [hg] at hgn
    obtain ⟨j, hj⟩ := hgn
    change n = p*j at hj
    have hp0 : 0 < p := hp.pos
    have hn0 : 0 < n := by omega
    have hnp : n < 2*p := by dsimp [p]; omega
    have hj1 : j = 1 := by
      by_cases hz : j = 0
      · simp [hz] at hj
        omega
      · by_contra! hne
        have h2 : 2 ≤ j := by omega
        have hle : p*2 ≤ p*j := Nat.mul_le_mul_left _ h2
        exact (not_lt_of_ge (hle.trans_eq hj.symm)) (by simpa only [Nat.mul_comm] using hnp)
    subst j
    rw [Nat.mul_one] at hj
    exact False.elim (hn (hj.symm ▸ hp))

private theorem row_product_composite {a k d : ℕ} (ha : 1 < a) (hcomp : ¬a.Prime) :
    ¬((a*k)*d).Prime := by
  intro h
  have haDvd : a ∣ (a*k)*d := (dvd_mul_right a k).trans (dvd_mul_right (a*k) d)
  rcases (Nat.dvd_prime h).mp haDvd with ha1 | haEq
  · omega
  · exact hcomp (haEq.symm ▸ h)

private theorem prime_row_coprime {N a k d : ℕ} (ha : 1 < a) (hcomp : ¬a.Prime)
    (hk : 0 < k) (hd : d ∈ rowIntegers N (a*k)) (hp : (N-(a*k)*d).Prime) :
    k.Coprime N ∧ d.Coprime N := by
  have hm : 0 < 3*(a*k) := by positivity
  have hd' := mem_Icc.mp hd
  have hLo := (Nat.div_lt_iff_lt_mul hm).mp
    (show N/(3*(a*k)) < d from hd'.1)
  have hHi := (Nat.le_div_iff_mul_le hm).mp hd'.2
  rw [Nat.mul_comm d, Nat.mul_assoc] at hLo hHi
  have hcop := composite_reflection_coprime hLo (by omega : 3*((a*k)*d) < 2*N)
    (row_product_composite ha hcomp) hp
  obtain ⟨hak, hdN⟩ := Nat.coprime_mul_iff_left.mp hcop
  exact ⟨(Nat.coprime_mul_iff_left.mp hak).2, hdN⟩

noncomputable def longPrimeTerm (N a k d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℝ)*Real.log (k : ℝ)/Real.log ((d*k : ℕ) : ℝ)) *
    primeIndicator (N-(a*k)*d)

/-- A long divisor row can be restricted to coprime complementary
factors k≥2 and coprime squarefree divisors d, keeping the signed sum
and its exact central window. -/
theorem long_prime_divisor_row_reduced (N D a : ℕ) (ha : 1 < a) (hcomp : ¬a.Prime) :
    (∑ w ∈ rowIntegers N a,
      (∑ d ∈ w.divisors.filter (fun d => D < a*d), mangoldtDivisorWeight w d) *
        primeIndicator (N-a*w)) =
      ∑ k ∈ (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N),
        ∑ d ∈ (rowIntegers N (a*k)).filter
          (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d), longPrimeTerm N a k d := by
  classical
  let K := (Icc 1 N).filter (fun k => 3*D*k < 2*N)
  let R := (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N)
  let S := fun k => (rowIntegers N (a*k)).filter (fun d => D < a*d)
  let T := fun k => (rowIntegers N (a*k)).filter
    (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d)
  have hK {k : ℕ} (hk : k ∈ K) : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hT (k : ℕ) : T k ⊆ S k := by
    intro d hd
    obtain ⟨hrow, hshort, _, _⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hrow, hshort⟩
  have hR : R ⊆ K := by
    intro k hk
    obtain ⟨hI, hb, _⟩ := mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans hlo, hhi⟩, hb⟩
  have hInner (k : ℕ) (hk : k ∈ K) :
      (∑ d ∈ S k, longPrimeTerm N a k d) = ∑ d ∈ T k, longPrimeTerm N a k d := by
    symm
    apply sum_subset (hT k)
    intro d hd hnot
    obtain ⟨hrow, hD⟩ := mem_filter.mp hd
    by_cases hsf : Squarefree d
    · have hn : ¬(N-(a*k)*d).Prime := fun hp =>
        hnot (mem_filter.mpr ⟨hrow, hD, (prime_row_coprime ha hcomp (hK hk) hrow hp).2, hsf⟩)
      simp [longPrimeTerm, primeIndicator, hn]
    · simp [longPrimeTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  have hOuter (k : ℕ) (hk : k ∈ K) (hnot : k ∉ R) :
      (∑ d ∈ T k, longPrimeTerm N a k d) = 0 := by
    obtain ⟨hI, hb⟩ := mem_filter.mp hk
    obtain ⟨hk0, hkN⟩ := mem_Icc.mp hI
    apply sum_eq_zero
    intro d hd
    by_cases hk2 : 2 ≤ k
    · have hn : ¬(N-(a*k)*d).Prime := fun hp => hnot (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hk2, hkN⟩, hb, (prime_row_coprime ha hcomp (hK hk)
          (mem_filter.mp hd).1 hp).1⟩)
      simp [longPrimeTerm, primeIndicator, hn]
    · have h1 : k = 1 := by omega
      simp [longPrimeTerm, h1]
  change _ = ∑ k ∈ R, ∑ d ∈ T k, longPrimeTerm N a k d
  calc
    _ = ∑ k ∈ K, ∑ d ∈ S k, longPrimeTerm N a k d := by
      simp_rw [sum_mul]
      rw [long_divisor_row_eq_complement N D a (Nat.zero_lt_one.trans ha)
        (fun w d => mangoldtDivisorWeight w d * primeIndicator (N-a*w))]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro d hd
      have hd0 : 0 < d :=
        (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp (mem_filter.mp hd).1).1
      simp only [mangoldtDivisorWeight, longPrimeTerm, Nat.mul_div_cancel_left k hd0]
      rw [show a*(d*k) = (a*k)*d by ring]
    _ = ∑ k ∈ K, ∑ d ∈ T k, longPrimeTerm N a k d := sum_congr rfl hInner
    _ = _ := (sum_subset hR hOuter).symm

#print axioms composite_reflection_coprime
#print axioms long_prime_divisor_row_reduced


/-- The full long part of the switching box has this reduced
two-variable sum over the complement k and divisor d. -/
theorem divisorPrimeBlock_long_eq_reduced (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    divisorPrimeBlock N cut (fun a d => D < a*d) =
      ∑ uv ∈ switchPairs N cut,
        let a := uv.1*uv.2
        ∑ k ∈ (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N),
          ∑ d ∈ (rowIntegers N (a*k)).filter
            (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d), longPrimeTerm N a k d := by
  classical
  unfold divisorPrimeBlock
  apply sum_congr rfl
  intro uv huv
  obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have huP := (mem_filter.mp hu).2
  have hvP := (mem_filter.mp hv).2
  have ha : 1 < uv.1*uv.2 := huP.one_lt.trans_le (Nat.le_mul_of_pos_right _ hvP.pos)
  simpa only using long_prime_divisor_row_reduced N D (uv.1*uv.2) ha
    (Nat.not_prime_mul huP.ne_one hvP.ne_one)

#print axioms divisorPrimeBlock_long_eq_reduced

/-- The unweighted signed prefix retains the Möbius sign before
summation over the semiprime row and its complementary factor. -/
noncomputable def longSignedPrefix (N D a k t : ℕ) : ℝ :=
  ∑ d ∈ (Icc (max (N/(3*(a*k))) (D/a)) t).filter
      (fun d => max (N/(3*(a*k))) (D/a) < d ∧ d.Coprime N ∧ Squarefree d),
    (ArithmeticFunction.moebius d : ℝ)*primeIndicator (N-(a*k)*d)

private theorem longPrefix_difference {N D a k d : ℕ}
    (hLower : max (N/(3*(a*k))) (D/a) < d) :
    longSignedPrefix N D a k d-longSignedPrefix N D a k (d-1) =
      (if d.Coprime N ∧ Squarefree d then
        (ArithmeticFunction.moebius d : ℝ)*primeIndicator (N-(a*k)*d) else 0) := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt hLower
  unfold longSignedPrefix
  simp only [sum_filter]
  have hsum := sum_Icc_succ_top (f := fun j : ℕ =>
    if max (N/(3*(a*k))) (D/a) < j ∧ j.Coprime N ∧ Squarefree j then
      (ArithmeticFunction.moebius j : ℝ)*primeIndicator (N-(a*k)*j) else 0)
    (show max (N/(3*(a*k))) (D/a) ≤ (d-1)+1 by omega)
  rw [show d-1+1 = d by omega] at hsum
  rw [hsum]
  simp only [hLower, true_and, add_sub_cancel_left]

/-- Exact Abel summation for the long signed correlation in one row.
No absolute value is applied to an individual Möbius summand. -/
theorem long_prime_row_abel (N D a k : ℕ) (ha : 0 < a) :
    let L := max (N/(3*(a*k))) (D/a)
    let U := (2*N-1)/(3*(a*k))
    let g := fun d : ℕ => Real.log (k : ℝ)/Real.log ((d*k : ℕ) : ℝ)
    L < U →
      (∑ d ∈ (rowIntegers N (a*k)).filter
          (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d), longPrimeTerm N a k d) =
        g U*longSignedPrefix N D a k U +
          ∑ d ∈ Ico (L+1) U, (g d-g (d+1))*longSignedPrefix N D a k d := by
  classical
  dsimp only
  intro hLU
  let L := max (N/(3*(a*k))) (D/a)
  let U := (2*N-1)/(3*(a*k))
  let g := fun d : ℕ => Real.log (k : ℝ)/Real.log ((d*k : ℕ) : ℝ)
  have hset :
      (rowIntegers N (a*k)).filter (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d) =
        (Ioc L U).filter (fun d => d.Coprime N ∧ Squarefree d) := by
    ext d
    simp only [rowIntegers, mem_filter, mem_Icc, mem_Ioc, L, U, max_lt_iff]
    have hDiv : D/a < d ↔ D < a*d := by rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm d]
    rw [← hDiv, Nat.succ_le_iff]
    tauto
  rw [hset, sum_filter]
  have hrow :
      (∑ d ∈ Ioc L U, if d.Coprime N ∧ Squarefree d then longPrimeTerm N a k d else 0) =
        ∑ d ∈ Ioc L U, g d *
          (longSignedPrefix N D a k d-longSignedPrefix N D a k (d-1)) := by
    apply sum_congr rfl
    intro d hd
    rw [longPrefix_difference (mem_Ioc.mp hd).1]
    by_cases hc : d.Coprime N ∧ Squarefree d
    · rw [ite_eq_left hc, ite_eq_left hc]
      dsimp only [g, longPrimeTerm]
      ring
    · simp [hc]
  rw [hrow, central_prefix_parts L U hLU]
  have hzero : longSignedPrefix N D a k L = 0 := by
    unfold longSignedPrefix
    simp only [L, Icc_self, sum_filter, sum_singleton, lt_self_iff_false, false_and, ite_false]
  rw [hzero, mul_zero, sub_zero]

#print axioms long_prime_row_abel

/-- The multiplicity of the divisor d at a fixed complementary factor k,
summed over the admissible semiprime rows of the actual switching box. -/
noncomputable def longColumnMass (N D : ℕ) (cut : ℕ → ℕ → Prop) (k d : ℕ) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N cut,
    let a := uv.1*uv.2
    if d ∈ (rowIntegers N (a*k)).filter (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d)
    then primeIndicator (N-(a*k)*d) else 0

noncomputable def longColumnPrefix (N D : ℕ) (cut : ℕ → ℕ → Prop) (k t : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 t, (ArithmeticFunction.moebius d : ℝ)*longColumnMass N D cut k d

noncomputable def longLogWeight (k d : ℕ) : ℝ :=
  Real.log (k : ℝ)/Real.log ((d*k : ℕ) : ℝ)

private theorem long_divisor_support {N m d : ℕ} (hd : d ∈ rowIntegers N m) :
    d ∈ Ioc 0 N := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hd
  by_cases hm : m = 0
  · simp [hm] at hl hu
    omega
  · have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 3*m)).mp hu
    have h₂ := Nat.mul_le_mul_left d (show 2 ≤ 3*m by omega)
    exact mem_Ioc.mpr ⟨(Nat.zero_lt_succ _).trans_le hl, by omega⟩

/-- At fixed k the logarithmic weight is common to all rows. Hence the
signed contributions from all rows can be added before Abel summation. -/
theorem divisorPrimeBlock_long_eq_columns (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    divisorPrimeBlock N cut (fun a d => D < a*d) =
      ∑ k ∈ (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N),
        ∑ d ∈ Ioc 0 N, longLogWeight k d *
          ((ArithmeticFunction.moebius d : ℝ)*longColumnMass N D cut k d) := by
  classical
  rw [divisorPrimeBlock_long_eq_reduced, sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [longColumnMass, mul_sum]
  rw [sum_comm (s := Ioc 0 N) (t := switchPairs N cut)]
  apply sum_congr rfl
  intro uv _
  let a := uv.1*uv.2
  let T := (rowIntegers N (a*k)).filter (fun d => D < a*d ∧ d.Coprime N ∧ Squarefree d)
  let f := fun d => longLogWeight k d *
    ((ArithmeticFunction.moebius d : ℝ)*(if d ∈ T then primeIndicator (N-(a*k)*d) else 0))
  change (∑ d ∈ T, longPrimeTerm N a k d) = ∑ d ∈ Ioc 0 N, f d
  calc
    _ = ∑ d ∈ T, f d := by
      apply sum_congr rfl
      intro d hd
      dsimp only [f]
      rw [ite_eq_left hd]
      unfold longPrimeTerm longLogWeight
      ring
    _ = _ := sum_subset (fun _ hd => long_divisor_support (mem_filter.mp hd).1)
      (fun d _ hd => by simp [f,hd])

private theorem longColumnPrefix_difference {N D k d : ℕ} (cut : ℕ → ℕ → Prop)
    (hd : 0 < d) :
    longColumnPrefix N D cut k d-longColumnPrefix N D cut k (d-1) =
      (ArithmeticFunction.moebius d : ℝ)*longColumnMass N D cut k d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold longColumnPrefix
  rw [Nat.succ_sub_one, sum_Ioc_succ_top (Nat.zero_le j), add_sub_cancel_left]

theorem long_column_abel (N D k : ℕ) (cut : ℕ → ℕ → Prop) (hN : 0 < N) :
    (∑ d ∈ Ioc 0 N, longLogWeight k d *
      ((ArithmeticFunction.moebius d : ℝ)*longColumnMass N D cut k d)) =
      longLogWeight k N*longColumnPrefix N D cut k N +
        ∑ d ∈ Ico 1 N, (longLogWeight k d-longLogWeight k (d+1))*longColumnPrefix N D cut k d := by
  have h := central_prefix_parts 0 N hN (longLogWeight k) (longColumnPrefix N D cut k)
  have hzero : longColumnPrefix N D cut k 0 = 0 := by simp [longColumnPrefix]
  rw [hzero, mul_zero, sub_zero] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro d hd
  rw [longColumnPrefix_difference cut (mem_Ioc.mp hd).1]

private theorem longLogWeight_bounds {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    0 ≤ longLogWeight k d ∧ longLogWeight k (d+1) ≤ longLogWeight k d := by
  have h : 1 < d*k := (show 1 < k by omega).trans_le (by
    simpa only [one_mul] using Nat.mul_le_mul_right k hd)
  have hpos := Real.log_pos (show (1 : ℝ) < ((d*k : ℕ) : ℝ) by exact_mod_cast h)
  have hnum := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hstep : d*k ≤ (d+1)*k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨div_nonneg hnum.le hpos.le, div_le_div_of_nonneg_left hnum.le hpos
    (Real.log_le_log (by positivity : 0 < ((d*k : ℕ) : ℝ)) (by exact_mod_cast hstep))⟩

/-- A one-sided bound for the true long block: there is no absolute
value or separate maximum on any individual semiprime row. -/
theorem long_block_le_column_prefix (N D : ℕ) (cut : ℕ → ℕ → Prop) (B : ℕ → ℝ)
    (hB : ∀ k ∈ (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N),
      ∀ d ∈ Ioc 0 N, longColumnPrefix N D cut k d ≤ B k) :
    divisorPrimeBlock N cut (fun a d => D < a*d) ≤
      ∑ k ∈ (Icc 2 N).filter (fun k => 3*D*k < 2*N ∧ k.Coprime N), B k := by
  classical
  rw [divisorPrimeBlock_long_eq_columns]
  apply sum_le_sum
  intro k hk
  obtain ⟨hk₂,hkN⟩ := mem_Icc.mp (mem_filter.mp hk).1
  have hN : 0 < N := by omega
  rw [long_column_abel N D k cut hN]
  have htel : ∀ U : ℕ, 1 ≤ U →
      (∑ d ∈ Ico 1 U, (longLogWeight k d-longLogWeight k (d+1))) =
        longLogWeight k 1-longLogWeight k U := by
    intro U hU
    induction U, hU using Nat.le_induction with
    | base => simp
    | succ U hU ih => rw [sum_Ico_succ_top hU, ih]; ring
  have hone : longLogWeight k 1 = 1 := by
    simp [longLogWeight, (Real.log_pos (show (1 : ℝ) < k by
      exact_mod_cast (show 1 < k by omega))).ne']
  calc
    _ ≤ longLogWeight k N*B k +
        ∑ d ∈ Ico 1 N, (longLogWeight k d-longLogWeight k (d+1))*B k := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hB k hk N (mem_Ioc.mpr ⟨hN, le_rfl⟩))
          (longLogWeight_bounds hk₂ hN).1
      · apply sum_le_sum
        intro d hd
        obtain ⟨hl,hu⟩ := mem_Ico.mp hd
        exact mul_le_mul_of_nonneg_left (hB k hk d (mem_Ioc.mpr ⟨hl,hu.le⟩))
          (sub_nonneg.mpr (longLogWeight_bounds hk₂ hl).2)
    _ = B k := by rw [← sum_mul, htel N hN, hone]; ring

#print axioms divisorPrimeBlock_long_eq_columns
#print axioms long_column_abel
#print axioms long_block_le_column_prefix

end RoughFifthSwitch
