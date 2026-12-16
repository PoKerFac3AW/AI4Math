import BlueGaussianAverage
import BlueClusterEnergy

open Finset MeasureTheory
set_option maxHeartbeats 800000
namespace BlueGaussianLattice
noncomputable section

def q : ℝ := Real.exp (-(1:ℝ)/4)
def budget : ℝ := BlueGaussianAverage.mass * ∑' z : ℤ, q ^ z.natAbs

/-- Integer-spaced configurations have a quadratic resonance at frequency two pi. -/
theorem resonance (s : Finset ℤ) :
    BlueMicroPairs.form s (fun n => (n : ℝ)) (fun _ _ => 1) (2*Real.pi) =
      (s.card : ℝ)^2 := by
  unfold BlueMicroPairs.form
  have h (i j : ℤ) : Real.cos (2*Real.pi*((i:ℝ)-j)) = 1 := by
    have he : 2*Real.pi*((i:ℝ)-j) = ((i-j:ℤ):ℝ)*(2*Real.pi) := by push_cast; ring
    rw [he, Real.cos_int_mul_two_pi]
  simp only [h, one_mul, sum_const, nsmul_eq_mul]
  ring

private theorem gaussian_le (z : ℤ) :
    Real.exp (-((z:ℝ)^2)/4) ≤ q ^ z.natAbs := by
  have hnat : (z.natAbs : ℝ) ≤ (z.natAbs : ℝ)^2 := by
    by_cases hz : z.natAbs = 0
    · simp [hz]
    · have h1 : (1:ℝ) ≤ (z.natAbs:ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      nlinarith
  have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by
    simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [he] at hnat
  unfold q
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- All Gaussian averages have a linear bound, including averages centered at a resonance. -/
theorem average_bound (s : Finset ℤ) (a : ℝ) :
    (∫ u : ℝ, Real.exp (-(u^2)) *
      BlueMicroPairs.form s (fun n => (n:ℝ)) (fun _ _ => 1) (a+u)) ≤
      budget * (s.card:ℝ) := by
  have h := BlueGaussianAverage.form_average_le s (fun n => (n:ℝ))
    (fun _ _ => 1) a 1 (by intros; norm_num)
  simp only [one_mul] at h
  have he : (∑ i ∈ s, ∑ j ∈ s, Real.exp (-(((i:ℝ)-j)^2)/4)) ≤
      (∑' z : ℤ, q^z.natAbs) * (s.card:ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, q ^ (i-j).natAbs := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        simpa only [Int.cast_sub] using gaussian_le (i-j)
      _ ≤ (∑' z : ℤ, q^z.natAbs) * (s.card:ℝ) := by
        have hq : 0 ≤ q := (Real.exp_pos _).le
        have hql : q < 1 := by
          unfold q
          exact Real.exp_lt_one_iff.mpr (by norm_num)
        simpa using BlueClusterEnergy.geometric_bound s (fun _ => 1) hq hql
  calc
    _ ≤ BlueGaussianAverage.mass *
        (∑ i ∈ s, ∑ j ∈ s, Real.exp (-(((i:ℝ)-j)^2)/4)) := h
    _ ≤ BlueGaussianAverage.mass * ((∑' z : ℤ, q^z.natAbs) * (s.card:ℝ)) :=
      mul_le_mul_of_nonneg_left he BlueGaussianAverage.mass_nonneg
    _ = budget * (s.card:ℝ) := by unfold budget; ring

/-- Rescaling the lattice preserves coherent peaks for arbitrary weights. -/
theorem scaled_resonance (s : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (L : ℝ) (hL : L ≠ 0) :
    BlueMicroPairs.form s (fun n => (n:ℝ)/L) w (2*Real.pi*L) =
      ∑ i ∈ s, ∑ j ∈ s, w i j := by
  unfold BlueMicroPairs.form
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have he : (2*Real.pi*L)*((i:ℝ)/L-(j:ℝ)/L) =
      ((i-j:ℤ):ℝ)*(2*Real.pi) := by
    push_cast
    field_simp [hL]
  rw [he, Real.cos_int_mul_two_pi, mul_one]

/-- The average bound survives bounded positive pair weights and lattice rescaling. -/
theorem scaled_average_bound (s : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (L a : ℝ) (hL : L ≠ 0)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j ∧ w i j ≤ 1) :
    (∫ u : ℝ, Real.exp (-(u^2)) *
      BlueMicroPairs.form s (fun n => (n:ℝ)/L) w (a+L*u)) ≤
      budget * (s.card:ℝ) := by
  have h := BlueGaussianAverage.form_average_le s (fun n => (n:ℝ)/L)
    w a L (fun i hi j hj => (hw i hi j hj).1)
  have he (i j : ℤ) : L*((i:ℝ)/L-(j:ℝ)/L) = (i:ℝ)-j := by
    field_simp [hL]
  simp_rw [he] at h
  have hm : (∑ i ∈ s, ∑ j ∈ s, w i j * Real.exp (-(((i:ℝ)-j)^2)/4)) ≤
      ∑ i ∈ s, ∑ j ∈ s, Real.exp (-(((i:ℝ)-j)^2)/4) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hw i hi j hj).2
  have hz := average_bound s 0
  have heq := BlueGaussianAverage.form_average s (fun n => (n:ℝ)) (fun _ _ => 1) 0 1
  simp only [one_mul, zero_mul, Real.cos_zero, mul_one] at heq
  rw [heq] at hz
  exact h.trans ((mul_le_mul_of_nonneg_left hm BlueGaussianAverage.mass_nonneg).trans hz)
/-- On a block of diameter at most L, the actual Lorentzian weights stay large. -/
theorem lorentzian_weight_bounds (d L : ℝ) (hL : 0 < L) (hd : |d| ≤ L) :
    (4/5:ℝ) ≤ 4 / (4 + (d/L)^2) ∧ 4 / (4 + (d/L)^2) ≤ 1 := by
  have hs : (d/L)^2 ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one (d/L)).mpr
    rw [abs_div, abs_of_pos hL]
    exact (div_le_one hL).mpr hd
  have hp : 0 < 4 + (d/L)^2 := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  · apply (div_le_one hp).mpr
    nlinarith [sq_nonneg (d/L)]
/-- A short lattice block also has a quadratic peak with Montgomery's pair weight. -/
theorem lorentzian_peak (s : Finset ℤ) (L : ℝ) (hL : 0 < L)
    (hspan : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ L) :
    (4/5:ℝ) * (s.card:ℝ)^2 ≤
      BlueMicroPairs.form s (fun n => (n:ℝ)/L)
        (fun i j => 4 / (4 + (((i:ℝ)-j)/L)^2)) (2*Real.pi*L) := by
  rw [scaled_resonance s _ L (ne_of_gt hL)]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (4/5:ℝ) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact (lorentzian_weight_bounds ((i:ℝ)-j) L hL (hspan i hi j hj)).1
end
end BlueGaussianLattice
#print axioms BlueGaussianLattice.resonance
#print axioms BlueGaussianLattice.average_bound

#print axioms BlueGaussianLattice.scaled_resonance
#print axioms BlueGaussianLattice.scaled_average_bound


#print axioms BlueGaussianLattice.lorentzian_weight_bounds


#print axioms BlueGaussianLattice.lorentzian_peak

