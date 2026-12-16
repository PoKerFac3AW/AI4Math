import BlueRHShiftedPairs
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

def num (s : Finset ℕ) (x : ℕ → ℝ) (b r : ℝ) :=
  ∑ i ∈ s, ((s.filter (fun k => |x i - x k - b| ≤ r)).card : ℝ)

lemma num_mono (s : Finset ℕ) (x : ℕ → ℝ) (b : ℝ) {r d : ℝ} (h : r ≤ d) :
    num s x b r ≤ num s x b d := by
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk, he.trans h⟩

lemma num_join (s : Finset ℕ) (x : ℕ → ℝ) (b r d : ℝ) :
    num s x b (r+d) ≤ num s x (b-d) r + num s x (b+r) d := by
  unfold num
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro k hk
  obtain ⟨hk,hh⟩ := mem_filter.mp hk
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  by_cases hx : x i - x k ≤ b+r-d
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hk,abs_le.mpr ⟨by linarith,by linarith⟩⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hk,abs_le.mpr ⟨by linarith,by linarith⟩⟩))

theorem wide_pairs (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
        (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
        ∀ b W : ℝ, 0 ≤ W → num s (fun i => (Z.zero i).im) b W
          ≤ (1+W*Real.log T)*(K*T*Real.log T) := by
  obtain ⟨K,hK,hp⟩ := shifted_pairs hRH
  refine ⟨K,hK,?_⟩
  intro T hT Z s hs b W hW
  have hT0 := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL := (Real.le_log_iff_exp_le hT0).2 hT
  have hL0 : 0 < Real.log T := by linarith
  let x := fun i => (Z.zero i).im
  let r := 1/Real.log T
  let A := K*T*Real.log T
  have part (n : ℕ) (u : ℝ) : num s x u (((n:ℝ)+1)*r) ≤ ((n:ℝ)+1)*A := by
    induction n generalizing u with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul]
      exact hp T hT Z s hs u
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,show ((n:ℝ)+1+1)*A = ((n:ℝ)+1)*A+A by ring]
      exact (num_join s x u (((n:ℝ)+1)*r) r).trans (add_le_add (ih _) (hp T hT Z s hs _))
  let n := ⌊W*Real.log T⌋₊
  have hlo : (n:ℝ) ≤ W*Real.log T := Nat.floor_le (by positivity)
  have hup : W*Real.log T < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hw : W ≤ ((n:ℝ)+1)*r := by
    unfold r
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hL0]
    exact hup.le
  refine (num_mono s x b hw).trans ((part n b).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms wide_pairs
end
end BlueRHMicro

