import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PM838

open scoped Classical in
/-- If each m-element subset contains an eligible k-element subset, the
number of eligible k-element subsets is at least choose(n,k)/choose(m,k). -/
theorem choose_le_count_mul_choose {α : Type*} (P : Finset α) (k m : ℕ)
    (eligible : Finset α → Prop) (hkm : k ≤ m) (hm : m ≤ P.card)
    (hLocal : ∀ U ⊆ P, U.card = m →
      ∃ Q ⊆ U, Q.card = k ∧ eligible Q) :
    P.card.choose k ≤ ((P.powersetCard k).filter eligible).card * m.choose k := by
  let C := (P.powersetCard k).filter eligible
  let ext (Q : Finset α) := (P.powersetCard m).filter (fun U => Q ⊆ U)
  have hcover : P.powersetCard m ⊆ C.biUnion ext := by
    intro U hU
    obtain ⟨hUP, hcU⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨Q, hQU, hcQ, he⟩ := hLocal U hUP hcU
    exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hQU.trans hUP, hcQ⟩, he⟩,
      Finset.mem_filter.mpr ⟨hU, hQU⟩⟩
  have hcount : P.card.choose m ≤ C.card * (P.card - k).choose (m - k) := calc
    _ = (P.powersetCard m).card := (Finset.card_powersetCard m P).symm
    _ ≤ (C.biUnion ext).card := Finset.card_le_card hcover
    _ ≤ ∑ Q ∈ C, (ext Q).card := Finset.card_biUnion_le
    _ = ∑ _Q ∈ C, (P.card - k).choose (m - k) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      obtain ⟨hQP, hcQ⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1
      change ((P.powersetCard m).filter (fun U => Q ⊆ U)).card = _
      rw [Finset.card_filter_powersetCard_subset Q P m hQP (hcQ ▸ hkm), hcQ]
    _ = _ := by simp
  let c := (P.card - k).choose (m - k)
  have hc : 0 < c := Nat.choose_pos (Nat.sub_le_sub_right hm k)
  have hmul : P.card.choose k * c ≤ (C.card * m.choose k) * c := calc
    _ = P.card.choose m * m.choose k := (Nat.choose_mul hkm).symm
    _ ≤ (C.card * c) * m.choose k := Nat.mul_le_mul_right _ hcount
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hc

abbrev Point := EuclideanSpace ℝ (Fin 2)

def ConvexPos (S : Finset Point) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ ((S : Set Point) \ {a})

def NonTrilinear (P : Finset Point) : Prop :=
  ∀ T : Finset Point, T ⊆ P → T.card = 3 → ¬ Collinear ℝ (T : Set Point)

noncomputable def numConvex (P : Finset Point) : ℕ := by
  classical
  exact (P.powerset.filter ConvexPos).card

noncomputable def countMinimum (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ P : Finset Point, P.card = n ∧ NonTrilinear P ∧ numConvex P = r}

/-- A local convex-subset threshold yields a lower bound for the exact
minimum appearing in the frozen statement. -/
theorem choose_le_minimum_mul_choose (n m k : ℕ) (hkm : k ≤ m) (hmn : m ≤ n)
    (hNonempty : ∃ P : Finset Point, P.card = n ∧ NonTrilinear P)
    (hLocal : ∀ U : Finset Point, U.card = m → NonTrilinear U →
      ∃ Q ⊆ U, Q.card = k ∧ ConvexPos Q) :
    n.choose k ≤ countMinimum n * m.choose k := by
  classical
  have hValues : {r : ℕ | ∃ P : Finset Point, P.card = n ∧ NonTrilinear P ∧
      numConvex P = r}.Nonempty := by
    obtain ⟨P, hn, hg⟩ := hNonempty
    exact ⟨numConvex P, P, hn, hg, rfl⟩
  obtain ⟨P, hP, hg, hMin⟩ := Nat.sInf_mem hValues
  change numConvex P = countMinimum n at hMin
  have hChoose : P.card.choose k ≤ ((P.powersetCard k).filter ConvexPos).card * m.choose k :=
    choose_le_count_mul_choose P k m ConvexPos hkm (hP ▸ hmn) (by
      intro U hUP hU
      exact hLocal U hU (fun T hTU hT => hg T (hTU.trans hUP) hT))
  have hCard : ((P.powersetCard k).filter ConvexPos).card ≤ numConvex P := by
    apply Finset.card_le_card
    intro Q hQ
    obtain ⟨hQ, hconvex⟩ := Finset.mem_filter.mp hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hQ).1, hconvex⟩
  simpa only [hP, hMin] using hChoose.trans (Nat.mul_le_mul_right (m.choose k) hCard)

/-- The transfer also yields a simpler real-power lower bound whose
logarithm is suited to quadratic-logarithm scale estimates. -/
theorem power_le_minimum (n m k : ℕ) (hm : 0 < m) (hkm : k ≤ m) (hmn : m ≤ n)
    (hNonempty : ∃ P : Finset Point, P.card = n ∧ NonTrilinear P)
    (hLocal : ∀ U : Finset Point, U.card = m → NonTrilinear U →
      ∃ Q ⊆ U, Q.card = k ∧ ConvexPos Q) :
    (((n + 1 - k : ℕ) : ℝ) / (m : ℝ)) ^ k ≤ (countMinimum n : ℝ) := by
  have hChoose : (n.choose k : ℝ) ≤ (countMinimum n : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast choose_le_minimum_mul_choose n m k hkm hmn hNonempty hLocal
  have hFact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hBound :
      ((↑(n + 1 - k) : ℝ) ^ k / (k.factorial : ℝ)) ≤
        (countMinimum n : ℝ) * ((m : ℝ) ^ k / (k.factorial : ℝ)) := calc
    _ ≤ (n.choose k : ℝ) := Nat.pow_le_choose k n
    _ ≤ (countMinimum n : ℝ) * (m.choose k : ℝ) := hChoose
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k m) (by positivity)
  rw [← mul_div_assoc] at hBound
  have hMul := (div_le_div_iff_of_pos_right hFact).mp hBound
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hM k)).mpr hMul


/-- At a large enough outer scale, a local convex k-subset threshold supplies
an explicit logarithmic lower bound for the original minimum. -/
theorem log_minimum_ge_of_scale (n m k : ℕ) (hm : 0 < m) (hkm : k ≤ m)
    (hScale : m * m + m ≤ n)
    (hNonempty : ∃ P : Finset Point, P.card = n ∧ NonTrilinear P)
    (hLocal : ∀ U : Finset Point, U.card = m → NonTrilinear U →
      ∃ Q ⊆ U, Q.card = k ∧ ConvexPos Q) :
    (k : ℝ) * Real.log (m : ℝ) ≤ Real.log (countMinimum n : ℝ) := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmn : m ≤ n := by omega
  have hSub : m * m ≤ n + 1 - k := by omega
  have hRatio : (m : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) / (m : ℝ) := by
    exact (le_div_iff₀ hmr).mpr (by exact_mod_cast hSub)
  have hPower : (m : ℝ) ^ k ≤ (countMinimum n : ℝ) :=
    (pow_le_pow_left₀ hmr.le hRatio k).trans
      (power_le_minimum n m k hm hkm hmn hNonempty hLocal)
  have hlog := Real.log_le_log (pow_pos hmr k) hPower
  rwa [Real.log_pow] at hlog


theorem convexPos_of_not_collinear_three (T : Finset Point) (hcard : T.card = 3)
    (hGeom : ¬ Collinear ℝ (T : Set Point)) : ConvexPos T := by
  classical
  intro a ha hHull
  let E := T.erase a
  have hEcard : E.card = 2 := by simp [E, Finset.card_erase_of_mem ha, hcard]
  have hCol : Collinear ℝ (E : Set Point) := by
    obtain ⟨b, c, _, hEq⟩ := Finset.card_eq_two.mp hEcard
    rw [hEq]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using collinear_pair ℝ b c
  have hAff : a ∈ affineSpan ℝ (E : Set Point) := by
    apply convexHull_subset_affineSpan (𝕜 := ℝ) (E : Set Point)
    simpa [E] using hHull
  have hInsert : insert a (E : Set Point) = (T : Set Point) := by
    rw [← Finset.coe_insert]
    exact congrArg (fun S : Finset Point => (S : Set Point)) (Finset.insert_erase ha)
  exact hGeom (hInsert ▸ (collinear_insert_iff_of_mem_affineSpan hAff).mpr hCol)

/-- In the finite range up to three points, under the frozen small-set
hypothesis, all subsets of an admissible configuration are convex. -/
theorem count_eq_pow_of_card_le_three (P : Finset Point) (hGeneral : NonTrilinear P)
    (hCard : P.card ≤ 3)
    (hSmall : ∀ S : Finset Point, S.card ≤ 2 → ConvexPos S) :
    numConvex P = 2 ^ P.card := by
  classical
  unfold numConvex
  rw [Finset.filter_true_of_mem, Finset.card_powerset]
  intro T hT
  have hTP := Finset.mem_powerset.mp hT
  have hcard : T.card ≤ 3 := (Finset.card_le_card hTP).trans hCard
  rcases eq_or_lt_of_le hcard with heq | hlt
  · exact convexPos_of_not_collinear_three T heq (hGeneral T hTP heq)
  · exact hSmall T (by omega)

end PM838

#print axioms PM838.choose_le_count_mul_choose
#print axioms PM838.choose_le_minimum_mul_choose
#print axioms PM838.power_le_minimum
#print axioms PM838.log_minimum_ge_of_scale
#print axioms PM838.convexPos_of_not_collinear_three
#print axioms PM838.count_eq_pow_of_card_le_three
