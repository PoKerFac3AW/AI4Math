import BluePair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset
namespace BlueMicroPairs
noncomputable section

def kernel (m : ℕ) (t : ℝ) : ℝ :=
  (∑ r ∈ range m, Real.cos (r*t))^2 + (∑ r ∈ range m, Real.sin (r*t))^2

theorem kernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ kernel m t := by
  unfold kernel
  positivity

theorem kernel_expand (m : ℕ) (t : ℝ) :
    kernel m t = ∑ r ∈ range m, ∑ q ∈ range m, Real.cos (((r:ℝ)-q)*t) := by
  unfold kernel
  simp only [sq, sum_mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [sub_mul, Real.cos_sub]

theorem kernel_close (m : ℕ) (t : ℝ) (ht : (m:ℝ)*|t| ≤ 1) :
    (m:ℝ)^2 / 4 ≤ kernel m t := by
  have hc : (m:ℝ)/2 ≤ ∑ r ∈ range m, Real.cos (r*t) := by
    calc
      _ = ∑ r ∈ range m, (1/2:ℝ) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have hrt : |(r:ℝ)*t| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          exact (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hr))) (abs_nonneg t)).trans ht
        have hs : ((r:ℝ)*t)^2 ≤ 1 := by
          have hp := abs_le.mp hrt
          nlinarith
        linarith [Real.one_sub_sq_div_two_le_cos (x := (r:ℝ)*t)]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold kernel
  nlinarith [sq_nonneg (∑ r ∈ range m, Real.sin (r*t))]

def form {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i j * Real.cos (t*(x i-x j))

def mass {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i j * kernel m (x i-x j)

theorem sum_four {ι κ α β : Type*} (a : Finset ι) (b : Finset κ)
    (c : Finset α) (d : Finset β) (f : ι → κ → α → β → ℝ) :
    (∑ i ∈ a, ∑ j ∈ b, ∑ r ∈ c, ∑ q ∈ d, f i j r q) =
      ∑ r ∈ c, ∑ q ∈ d, ∑ i ∈ a, ∑ j ∈ b, f i j r q := by
  calc
    _ = ∑ i ∈ a, ∑ r ∈ c, ∑ j ∈ b, ∑ q ∈ d, f i j r q := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = ∑ r ∈ c, ∑ i ∈ a, ∑ j ∈ b, ∑ q ∈ d, f i j r q := by rw [sum_comm]
    _ = ∑ r ∈ c, ∑ i ∈ a, ∑ q ∈ d, ∑ j ∈ b, f i j r q := by
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      rw [sum_comm]

theorem mass_expand {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (m : ℕ) :
    mass s x w m = ∑ r ∈ range m, ∑ q ∈ range m, form s x w ((r:ℝ)-q) := by
  unfold mass
  simp_rw [kernel_expand, mul_sum]
  exact sum_four s s (range m) (range m) _

theorem mass_upper {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (m : ℕ) (B C : ℝ) (hC : 0 ≤ C)
    (h : ∀ r ∈ range m, ∀ q ∈ range m,
      form s x w ((r:ℝ)-q) ≤ B + C*BluePair.w r q) :
    mass s x w m ≤ (m:ℝ)^2 * B + 8*m*C := by
  rw [mass_expand]
  calc
    _ ≤ ∑ r ∈ range m, ∑ q ∈ range m, (B+C*BluePair.w r q) :=
      sum_le_sum fun r hr => sum_le_sum fun q hq => h r hr q hq
    _ = (m:ℝ)^2*B + C*(∑ r ∈ range m, ∑ q ∈ range m, BluePair.w r q) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hb : (∑ r ∈ range m, ∑ q ∈ range m, BluePair.w r q) ≤ 8*m := by
        calc
          _ ≤ ∑ r ∈ range m, (8:ℝ) := sum_le_sum fun r hr => BluePair.row m r
          _ = _ := by simp; ring
      nlinarith

/-- Indices retain multiplicity even when their ordinates coincide. -/
def closePairs {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (m : ℕ) :=
  (s ×ˢ s).filter (fun p => (m:ℝ)*|x p.1-x p.2| ≤ 1)

theorem close_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (m : ℕ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hclose : ∀ p ∈ closePairs s x m, (1/2:ℝ) ≤ w p.1 p.2) :
    ((closePairs s x m).card:ℝ)*(m:ℝ)^2/8 ≤ mass s x w m := by
  have hp : ∀ p ∈ closePairs s x m,
      (m:ℝ)^2/8 ≤ w p.1 p.2 * kernel m (x p.1-x p.2) := by
    intro p h
    have hk := kernel_close m (x p.1-x p.2) (mem_filter.mp h).2
    have hh := hclose p h
    have hn := kernel_nonneg m (x p.1-x p.2)
    nlinarith
  calc
    _ = ∑ p ∈ closePairs s x m, (m:ℝ)^2/8 := by simp; ring
    _ ≤ ∑ p ∈ closePairs s x m, w p.1 p.2 * kernel m (x p.1-x p.2) :=
      sum_le_sum hp
    _ ≤ ∑ p ∈ s ×ˢ s, w p.1 p.2 * kernel m (x p.1-x p.2) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp hnot
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      exact mul_nonneg (hw p.1 hi p.2 hj) (kernel_nonneg _ _)
    _ = _ := by rw [sum_product]; rfl

theorem microscopic_count {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (m : ℕ) (hm : 0 < m) (T : ℝ) (hT : 0 ≤ T)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hclose : ∀ p ∈ closePairs s x m, (1/2:ℝ) ≤ w p.1 p.2)
    (hform : ∀ r ∈ range m, ∀ q ∈ range m,
      form s x w ((r:ℝ)-q) ≤ T*m + T*(m:ℝ)^2*BluePair.w r q) :
    ((closePairs s x m).card:ℝ) ≤ 72*T*m := by
  have hl := close_lower s x w m hw hclose
  have hu := mass_upper s x w m (T*m) (T*(m:ℝ)^2) (by positivity) hform
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  nlinarith [sq_pos_of_pos hm']

end
end BlueMicroPairs
#print axioms BlueMicroPairs.kernel_expand
#print axioms BlueMicroPairs.mass_expand
#print axioms BlueMicroPairs.close_lower
#print axioms BlueMicroPairs.microscopic_count

namespace BlueMicroPairs
noncomputable section
open Finset

def lorentz {ι : Type*} (x : ι → ℝ) (i j : ι) : ℝ := 4/(4+(x i-x j)^2)

theorem lorentz_nonneg {ι : Type*} (x : ι → ℝ) (i j : ι) :
    0 ≤ lorentz x i j := by unfold lorentz; positivity

theorem lorentz_close {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (m : ℕ) (hm : 0 < m) (p : ι × ι) (hp : p ∈ closePairs s x m) :
    (1/2:ℝ) ≤ lorentz x p.1 p.2 := by
  have h := (mem_filter.mp hp).2
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : |x p.1-x p.2| ≤ 1 := by nlinarith [abs_nonneg (x p.1-x p.2)]
  have hs : (x p.1-x p.2)^2 ≤ 1 := by
    have hh := abs_le.mp hd
    nlinarith
  unfold lorentz
  apply (le_div_iff₀ (by positivity : 0 < 4+(x p.1-x p.2)^2)).mpr
  linarith

/-- A finite Montgomery certificate bounds microscopic pairs, including multiplicities. -/
theorem montgomery_microscopic_count {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (m : ℕ) (hm : 0 < m) (T : ℝ) (hT : 0 ≤ T)
    (hform : ∀ r ∈ range m, ∀ q ∈ range m,
      form s x (lorentz x) ((r:ℝ)-q) ≤ T*m + T*(m:ℝ)^2*BluePair.w r q) :
    ((closePairs s x m).card:ℝ) ≤ 72*T*m :=
  microscopic_count s x (lorentz x) m hm T hT
    (fun i _ j _ => lorentz_nonneg x i j)
    (fun p hp => lorentz_close s x m hm p hp) hform

theorem sum_successors (J : ℕ) :
    (∑ j ∈ range J, ((j:ℝ)+1)) = (J:ℝ)*((J:ℝ)+1)/2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Summing microscopic pairs over dyadic heights costs a quadratic logarithm. -/
theorem microscopic_dyadic_budget {ι : Type*} [DecidableEq ι]
    (J : ℕ) (s : ℕ → Finset ι) (x : ℕ → ι → ℝ) (T : ℕ → ℝ)
    (hT : ∀ j ∈ range J, 0 < T j)
    (hform : ∀ j ∈ range J, ∀ r ∈ range (j+1), ∀ q ∈ range (j+1),
      form (s j) (x j) (lorentz (x j)) ((r:ℝ)-q) ≤
        T j*(j+1) + T j*((j+1:ℕ):ℝ)^2*BluePair.w r q) :
    (∑ j ∈ range J, ((closePairs (s j) (x j) (j+1)).card:ℝ)/T j) ≤
      36*(J:ℝ)*((J:ℝ)+1) := by
  calc
    _ ≤ ∑ j ∈ range J, 72*((j:ℝ)+1) := by
      apply sum_le_sum
      intro j hj
      apply (div_le_iff₀ (hT j hj)).mpr
      have h := montgomery_microscopic_count (s j) (x j) (j+1)
        (by omega) (T j) (hT j hj).le (by simpa only [Nat.cast_add, Nat.cast_one] using hform j hj)
      convert h using 1; push_cast; ring
    _ = _ := by rw [← mul_sum, sum_successors]; ring

end
end BlueMicroPairs
#print axioms BlueMicroPairs.montgomery_microscopic_count
#print axioms BlueMicroPairs.microscopic_dyadic_budget


namespace BlueMicroPairs
noncomputable section
open Finset

def tent (t : ℝ) : ℝ := max 0 (1-|t|)

theorem tent_cos_bound (v t : ℝ) : |tent t * Real.cos (v*t)| ≤ 1 := by
  have h0 : 0 ≤ tent t := le_max_left _ _
  have h1 : tent t ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg t])
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (Real.cos (v*t)), Real.abs_cos_le_one (v*t)]

def closeContribution {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ closePairs s x m, tent (x p.1-x p.2) * Real.cos (v*(x p.1-x p.2))

theorem close_contribution_le_card {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (m : ℕ) (v : ℝ) :
    |closeContribution s x m v| ≤ (closePairs s x m).card := by
  unfold closeContribution
  calc
    _ ≤ ∑ p ∈ closePairs s x m, |tent (x p.1-x p.2) * Real.cos (v*(x p.1-x p.2))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ closePairs s x m, (1:ℝ) := sum_le_sum fun p hp => tent_cos_bound _ _
    _ = _ := by simp

/-- The microscopic part of the actual signed triangular-gap form fits the budget. -/
theorem signed_microscopic_budget {ι : Type*} [DecidableEq ι]
    (J : ℕ) (s : ℕ → Finset ι) (x : ℕ → ι → ℝ) (T : ℕ → ℝ) (v : ℝ)
    (hT : ∀ j ∈ range J, 0 < T j)
    (hform : ∀ j ∈ range J, ∀ r ∈ range (j+1), ∀ q ∈ range (j+1),
      form (s j) (x j) (lorentz (x j)) ((r:ℝ)-q) ≤
        T j*(j+1) + T j*((j+1:ℕ):ℝ)^2*BluePair.w r q) :
    |∑ j ∈ range J, closeContribution (s j) (x j) (j+1) v / T j| ≤
      36*(J:ℝ)*((J:ℝ)+1) := by
  calc
    _ ≤ ∑ j ∈ range J, |closeContribution (s j) (x j) (j+1) v / T j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range J, ((closePairs (s j) (x j) (j+1)).card:ℝ) / T j := by
      apply sum_le_sum
      intro j hj
      rw [abs_div, abs_of_pos (hT j hj)]
      exact div_le_div_of_nonneg_right (close_contribution_le_card _ _ _ _) (hT j hj).le
    _ ≤ _ := microscopic_dyadic_budget J s x T hT hform

end
end BlueMicroPairs
#print axioms BlueMicroPairs.signed_microscopic_budget

