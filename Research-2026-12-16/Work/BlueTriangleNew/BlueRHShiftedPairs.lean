import BlueRHMicroPairs
open MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

/-- Charge each oriented shifted edge to a cheap endpoint. No grid or periodicity. -/
theorem shift_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (b r : ℝ) :
    (∑ i ∈ s, ((s.filter (fun j => |x i - x j - b| ≤ r)).card : ℝ))
      ≤ 2 * ∑ i ∈ s, ((s.filter (fun j => |x i - x j| ≤ 2*r)).card : ℝ) := by
  classical
  let E := fun i j => |x i - x j - b| ≤ r
  let A := fun i => s.filter fun j => E i j
  let B := fun j => s.filter fun i => E i j
  let R := fun i => s.filter fun j => |x i - x j| ≤ 2*r
  have cheap (i j : ι) (h : E i j) : (A i).card ≤ (R i).card ∨ (B j).card ≤ (R j).card := by
    have h1 : A i ⊆ R j := by
      intro k hk
      obtain ⟨hk',he⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hk',abs_le.mpr ?_⟩
      unfold E at h he
      obtain ⟨ha,hb⟩ := abs_le.mp h
      obtain ⟨hc,hd⟩ := abs_le.mp he
      constructor <;> linarith
    have h2 : B j ⊆ R i := by
      intro k hk
      obtain ⟨hk',he⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hk',abs_le.mpr ?_⟩
      unfold E at h he
      obtain ⟨ha,hb⟩ := abs_le.mp h
      obtain ⟨hc,hd⟩ := abs_le.mp he
      constructor <;> linarith
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    omega
  let f := fun i j => if E i j then (1:ℝ) else 0
  let L := fun i j => if (A i).card ≤ (R i).card then f i j else 0
  let H := fun i j => if (B j).card ≤ (R j).card then f i j else 0
  have hle (i j : ι) : f i j ≤ L i j + H i j := by
    by_cases h : E i j
    · rcases cheap i j h with h'|h'
      · simp only [L,H,f,if_pos h,if_pos h']; split <;> norm_num
      · simp only [L,H,f,if_pos h,if_pos h']; split <;> norm_num
    · simp [L,H,f,h]
  have left (i : ι) : ∑ j ∈ s, L i j ≤ ((R i).card : ℝ) := by
    by_cases h : (A i).card ≤ (R i).card
    · simp only [L,if_pos h,f,sum_boole]
      exact_mod_cast h
    · simp [L,h]
  have right (j : ι) : ∑ i ∈ s, H i j ≤ ((R j).card : ℝ) := by
    by_cases h : (B j).card ≤ (R j).card
    · simp only [H,if_pos h,f,sum_boole]
      exact_mod_cast h
    · simp [H,h]
  calc _ = ∑ i ∈ s, ∑ j ∈ s, f i j := by simp only [f, E, sum_boole]
       _ ≤ ∑ i ∈ s, ∑ j ∈ s, (L i j + H i j) :=
           sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
       _ ≤ _ := by
           simp only [sum_add_distrib]
           rw [sum_comm (f := H), two_mul]
           exact add_le_add (sum_le_sum fun i _ => left i) (sum_le_sum fun j _ => right j)

theorem shifted_pairs (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
        (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
        ∀ b : ℝ, (∑ i ∈ s, ((s.filter (fun k => |(Z.zero i).im - (Z.zero k).im - b| ≤ 1/Real.log T)).card : ℝ))
          ≤ K*T*Real.log T := by
  obtain ⟨K,hK,hp⟩ := pairs hRH
  refine ⟨2*K, by positivity, ?_⟩
  intro T hT Z s hs b
  apply (shift_le s (fun i => (Z.zero i).im) b (1/Real.log T)).trans
  rw [show 2*(1/Real.log T) = 2/Real.log T by ring, mul_assoc 2 K T, mul_assoc 2 (K*T)]
  exact mul_le_mul_of_nonneg_left (hp T hT Z s hs) (by norm_num)

#print axioms shifted_pairs
end
end BlueRHMicro

