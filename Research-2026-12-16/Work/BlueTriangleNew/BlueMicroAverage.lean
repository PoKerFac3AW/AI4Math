import BlueGaussianLattice

open Finset MeasureTheory
set_option maxHeartbeats 800000
namespace BlueMicroAverage
noncomputable section

def q : ℝ := Real.exp (-1/4)
def C : ℝ := Real.exp (1/2) * ∑' z : ℤ, q ^ z.natAbs

theorem C_nonneg : 0 ≤ C := by
  unfold C q
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)

lemma round_exp (u v : ℝ) :
    Real.exp (-((u-v)^2)/4) ≤ Real.exp (1/2) * q ^ (⌊u⌋-⌊v⌋).natAbs := by
  unfold q
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_natAbs,
      Int.cast_abs, Int.cast_sub]
  have h : |(⌊u⌋:ℝ) - ⌊v⌋| ≤ (u-v)^2 + 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [Int.floor_le u, Int.floor_le v,
      Int.lt_floor_add_one u, Int.lt_floor_add_one v, sq_nonneg (u-v+1/2),
      sq_nonneg (u-v-1/2)]
  linarith

theorem gauss_pairs {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (H r : ℝ) (hH : 0 < H) (hr : 1 ≤ H*r) :
    (∑ i ∈ s, ∑ j ∈ s, Real.exp (-((H*(x i-x j))^2)/4)) ≤
      C * ∑ i ∈ s, ((s.filter (fun j => |x i-x j| ≤ r)).card : ℝ) := by
  let b (i : ι) := ⌊H*x i⌋
  let a := s.image b
  let c (n : ℤ) : ℝ := ((s.filter (fun i => b i = n)).card : ℝ)
  have ha : ∀ i ∈ s, b i ∈ a := fun i hi => mem_image_of_mem _ hi
  have hf (f : ℤ → ℝ) : (∑ i ∈ s, f (b i)) = ∑ n ∈ a, f n * c n := by
    rw [← sum_fiberwise_of_maps_to' ha f]
    simp [c,mul_comm]
  have hclose (i j : ι) (he : b i = b j) : |x i-x j| ≤ r := by
    have he' : (⌊H*x i⌋:ℝ) = ⌊H*x j⌋ := by exact_mod_cast he
    apply le_of_mul_le_mul_left _ hH
    rw [← abs_of_pos hH, ← abs_mul, abs_of_pos hH, mul_sub]
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (H*x i), Int.floor_le (H*x j),
      Int.lt_floor_add_one (H*x i), Int.lt_floor_add_one (H*x j)]
  have he : (∑ n ∈ a, (c n)^2) ≤ ∑ i ∈ s, ((s.filter (fun j => |x i-x j| ≤ r)).card : ℝ) := by
    simp_rw [sq]
    rw [← hf c]
    apply sum_le_sum
    intro i hi
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hclose i j he.symm⟩
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  calc
    _ ≤ Real.exp (1/2) * ∑ i ∈ s, ∑ j ∈ s, q ^ (b i-b j).natAbs := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [mul_sub]
      exact round_exp _ _
    _ = Real.exp (1/2) * ∑ m ∈ a, ∑ n ∈ a, q ^ (m-n).natAbs * c m * c n := by
      congr 1
      rw [hf (fun m => ∑ j ∈ s, q ^ (m-b j).natAbs)]
      apply sum_congr rfl
      intro m hm
      rw [hf (fun n => q ^ (m-n).natAbs), sum_mul]
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ C * ∑ n ∈ a, (c n)^2 := by
      rw [C,mul_assoc]
      exact mul_le_mul_of_nonneg_left (BlueClusterEnergy.geometric_bound a c hq hq') (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left he C_nonneg

theorem average {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (a H r : ℝ) (hH : 0 < H) (hr : 1 ≤ H*r)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j ∧ w i j ≤ 1) :
    (∫ u : ℝ, Real.exp (-(u^2)) * BlueMicroPairs.form s x w (a+H*u)) ≤
    BlueGaussianAverage.mass * (C * ∑ i ∈ s, ((s.filter (fun j => |x i-x j| ≤ r)).card : ℝ)) := by
  apply (BlueGaussianAverage.form_average_le s x w a H (fun i hi j hj => (hw i hi j hj).1)).trans
  apply mul_le_mul_of_nonneg_left _ BlueGaussianAverage.mass_nonneg
  refine le_trans ?_ (gauss_pairs s x H r hH hr)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hw i hi j hj).2
end
end BlueMicroAverage
#print axioms BlueMicroAverage.average

