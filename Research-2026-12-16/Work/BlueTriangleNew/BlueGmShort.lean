import BlueGmBlock
import BlueShortBudget
open Finset BlueGmBlock BlueShortBudget
namespace BlueGmShort
noncomputable section
set_option maxHeartbeats 900000

def S (j : ℕ) (u : ℝ) :=
  ∑ m ∈ range j, spectral j (2^m) u / (2:ℝ)^m / (2:ℝ)^j

lemma compare (j : ℕ) (p q : ℕ → ℝ)
    (h : ∀ m ∈ range j, p m ≤ 56*(2:ℝ)^j + 2*q m) :
    (∑ m ∈ range j, p m / (2:ℝ)^m / (2:ℝ)^j) ≤
      112 + 2*(∑ m ∈ range j, q m / (2:ℝ)^m / (2:ℝ)^j) := by
  have hg : (∑ m ∈ range j, (1/2:ℝ)^m) ≤ 2 := by
    have hg' := geom_sum_mul (1/2:ℝ) j
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^j by positivity]
  calc
    _ ≤ ∑ m ∈ range j, (56*(1/2:ℝ)^m + 2*(q m/(2:ℝ)^m/(2:ℝ)^j)) := by
      apply sum_le_sum
      intro m hm
      refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h m hm)
        (by positivity)) (by positivity)).trans ?_
      rw [div_pow, one_pow]
      field_simp
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith

theorem equivalent (j : ℕ) (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    short j ≤ 112 + 2*S j u ∧ S j u ≤ 112 + 2*short j := by
  have hb (m : ℕ) (hm : m ∈ range j) := both j (2^m)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hm)) u hu hu'
  exact ⟨compare j (fun m => BlueCellAccounting.B (2^m) j) (fun m => spectral j (2^m) u)
    (fun m hm => (hb m hm).1), compare j (fun m => spectral j (2^m) u)
    (fun m => BlueCellAccounting.B (2^m) j) (fun m hm => (hb m hm).2)⟩
end
end BlueGmShort
#print axioms BlueGmShort.equivalent
