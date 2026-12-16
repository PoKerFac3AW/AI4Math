import BluePair
open Finset
namespace BlueSparseSigns
noncomputable section

def carrier (U : ℝ) (u : ℕ) (x b : ℝ) : ℝ := Real.cos (U / u * x + b)

def Reciprocal (s : Finset ℕ) (U C d : ℝ) (M : ℕ) : Prop :=
  ∀ j < M, ∀ x b : ℝ, (2:ℝ)^j/3 ≤ |x| → |x| ≤ 3*(2:ℝ)^j →
    (∑ u ∈ s, carrier U u x b) ≤ s.card*C*(d+(1/2:ℝ)^j)

theorem far (i j : ℕ) (h : i+2 ≤ j) (x y : ℝ)
    (hx : |x| ≤ 2*(2:ℝ)^i) (hy : (2:ℝ)^j ≤ |y|) (hy' : |y| ≤ 2*(2:ℝ)^j) :
    (2:ℝ)^j/3 ≤ |x+y| ∧ |x+y| ≤ 3*(2:ℝ)^j := by
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  rw [pow_add] at h2
  constructor
  · have a : |y| ≤ |x+y|+|x| := by
      simpa only [add_sub_cancel_left] using
        (show |x+y-x| ≤ |x+y|+|x| from abs_sub _ _)
    linarith
  · linarith [abs_add_le x y]

theorem high_pair (s : Finset ℕ) (U C d : ℝ) (M i j : ℕ)
    (hr : Reciprocal s U C d M) (hj : j < M) (h : i+2 ≤ j)
    (x y b c : ℝ) (hx : |x| ≤ 2*(2:ℝ)^i) (hy : (2:ℝ)^j ≤ |y|)
    (hy' : |y| ≤ 2*(2:ℝ)^j) :
    (∑ u ∈ s, carrier U u x b * carrier U u y c) ≤
      s.card*C*(d+(1/2:ℝ)^j) := by
  have p := far i j h x y hx hy hy'
  have q := far i j h x (-y) hx (by simpa using hy) (by simpa using hy')
  have a := hr j hj (x+y) (b+c) p.1 p.2
  have e := hr j hj (x+ -y) (b-c) q.1 q.2
  have t : 2 * (∑ u ∈ s, carrier U u x b * carrier U u y c) =
       (∑ u ∈ s, carrier U u (x+y) (b+c)) +
       (∑ u ∈ s, carrier U u (x+ -y) (b-c)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    unfold carrier
    rw [show U/u*(x+y)+(b+c) = (U/u*x+b)+(U/u*y+c) by ring,
        show U/u*(x+ -y)+(b-c) = (U/u*x+b)-(U/u*y+c) by ring,
        Real.cos_add (U/u*x+b) (U/u*y+c),Real.cos_sub]
    ring
  linarith

theorem ordered_pair (s : Finset ℕ) (U C d : ℝ) (M i j : ℕ)
    (hr : Reciprocal s U C d M) (hc : 2 ≤ C) (hd : 0 ≤ d)
    (hj : j < M) (h : i ≤ j)
    (x y b c : ℝ) (hx : |x| ≤ 2*(2:ℝ)^i) (hy : (2:ℝ)^j ≤ |y|)
    (hy' : |y| ≤ 2*(2:ℝ)^j) :
    (∑ u ∈ s, carrier U u x b * carrier U u y c) ≤
      s.card*C*(d+BluePair.w i j) := by
  have hC : 0 ≤ C := by linarith
  by_cases h' : i+2 ≤ j
  · apply (high_pair s U C d M i j hr hj h' x y b c hx hy hy').trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    unfold BluePair.w
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 3/4) j).trans
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · have hw : 1/2 ≤ BluePair.w i j := by
      unfold BluePair.w
      have hh : i-j+(j-i)=0 ∨ i-j+(j-i)=1 := by omega
      rcases hh with a|a <;> rw [a] <;> norm_num
    calc
      _ ≤ ∑ _u ∈ s, (1:ℝ) := by
        apply sum_le_sum
        intro u _
        apply (le_abs_self _).trans
        rw [abs_mul]
        simpa [carrier] using mul_le_mul (Real.abs_cos_le_one (U/u*x+b))
          (Real.abs_cos_le_one (U/u*y+c)) (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

def wave (U : ℝ) (r : ℕ → Finset ℕ) (a x b : ℕ → ℕ → ℝ) (i u : ℕ) : ℝ :=
  ∑ h ∈ r i, a i h * carrier U u (x i h) (b i h)

theorem shell_pair (s : Finset ℕ) (U C d R : ℝ) (M i j : ℕ)
    (hr : Reciprocal s U C d M) (hc : 2 ≤ C) (hd : 0 ≤ d)
    (hi : i < M) (hj : j < M) (r : ℕ → Finset ℕ) (a x b : ℕ → ℕ → ℝ)
    (ha : ∀ l < M, ∀ h ∈ r l, 0 ≤ a l h)
    (hb : ∀ l < M, ∑ h ∈ r l, a l h ≤ R)
    (hx : ∀ l < M, ∀ h ∈ r l, (2:ℝ)^l ≤ |x l h| ∧ |x l h| ≤ 2*(2:ℝ)^l) :
    (∑ u ∈ s, wave U r a x b i u * wave U r a x b j u) ≤
      R^2 * s.card*C*(d+BluePair.w i j) := by
  let Z : ℝ := s.card*C*(d+BluePair.w i j)
  have hC : 0 ≤ C := by linarith
  have hz : 0 ≤ Z := by unfold Z BluePair.w; positivity
  have pa : 0 ≤ ∑ h ∈ r i, a i h := sum_nonneg (ha i hi)
  have pb : 0 ≤ ∑ h ∈ r j, a j h := sum_nonneg (ha j hj)
  unfold wave
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ h ∈ r i, ∑ k ∈ r j, a i h * a j k * Z := by
      apply sum_le_sum
      intro h hh
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      have p := hx i hi h hh
      have q := hx j hj k hk
      have hab := mul_nonneg (ha i hi h hh) (ha j hj k hk)
      simp_rw [mul_mul_mul_comm (a i h) _ (a j k) _]
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hab
      rcases le_total i j with h'|h'
      · exact ordered_pair s U C d M i j hr hc hd hj h' _ _ _ _ p.2 q.1 q.2
      · have e := ordered_pair s U C d M j i hr hc hd hi h'
            (x j k) (x i h) (b j k) (b i h) q.2 p.1 p.2
        rw [show BluePair.w j i = BluePair.w i j by unfold BluePair.w; rw [add_comm]] at e
        simp_rw [mul_comm (carrier U _ (x j k) (b j k))] at e
        exact e
    _ = (∑ h ∈ r i, a i h) * (∑ k ∈ r j, a j k) * Z := by
      simp only [sum_mul]
      simp only [mul_sum]
      simp only [sum_mul]
    _ ≤ R^2 * Z := by
      apply mul_le_mul_of_nonneg_right _ hz
      rw [sq]
      exact mul_le_mul (hb i hi) (hb j hj) pb (pa.trans (hb i hi))
    _ = _ := by unfold Z; ring

set_option maxHeartbeats 800000 in
theorem square_sum (s : Finset ℕ) (U C d R : ℝ) (M : ℕ)
    (hr : Reciprocal s U C d M) (hc : 2 ≤ C) (hd : 0 ≤ d)
    (r : ℕ → Finset ℕ) (a x b : ℕ → ℕ → ℝ)
    (ha : ∀ l < M, ∀ h ∈ r l, 0 ≤ a l h)
    (hb : ∀ l < M, ∑ h ∈ r l, a l h ≤ R)
    (hx : ∀ l < M, ∀ h ∈ r l, (2:ℝ)^l ≤ |x l h| ∧ |x l h| ≤ 2*(2:ℝ)^l) :
    (∑ u ∈ s, (∑ i ∈ range M, wave U r a x b i u)^2) ≤
      M * (R^2 * s.card*C)*(M*d+8) := by
  have hC : 0 ≤ C := by linarith
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range M, R^2 * s.card*C*(M*d+8) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      apply (sum_le_sum fun j hj => shell_pair s U C d R M i j hr hc hd
        (mem_range.mp hi) (mem_range.mp hj) r a x b ha hb hx).trans
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right (BluePair.row M i) _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

def triangle (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
    (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)

theorem sparse (s : Finset ℕ) (U C d R Y : ℝ) (M : ℕ)
    (hr : Reciprocal s U C d M) (hc : 2 ≤ C) (hd : 0 ≤ d)
    (r : ℕ → Finset ℕ) (a x b : ℕ → ℕ → ℝ)
    (ha : ∀ l < M, ∀ h ∈ r l, 0 ≤ a l h)
    (hb : ∀ l < M, ∑ h ∈ r l, a l h ≤ R)
    (hx : ∀ l < M, ∀ h ∈ r l, (2:ℝ)^l ≤ |x l h| ∧ |x l h| ≤ 2*(2:ℝ)^l)
    (hw : ∀ u ∈ s, |triangle ⌊U*Y/u⌋₊| ≤
      3 * (R + |∑ i ∈ range M, wave U r a x b i u|)) :
    (∑ u ∈ s, (triangle ⌊U*Y/u⌋₊)^2) ≤
      18 * s.card * R^2 * (1 + M * C * (M*d+8)) := by
  let F := fun u : ℕ => ∑ i ∈ range M, wave U r a x b i u
  have ps : ∑ u ∈ s, (F u)^2 ≤ M * (R^2 * s.card*C)*(M*d+8) :=
    square_sum s U C d R M hr hc hd r a x b ha hb hx
  calc
    _ ≤ ∑ u ∈ s, 18 * (R^2 + (F u)^2) := by
      apply sum_le_sum
      intro u hu
      have a1 : |triangle ⌊U*Y/u⌋₊| ≤ 3 * (R + |F u|) := hw u hu
      have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      rw [sq_abs] at a2
      nlinarith [sq_nonneg (R - |F u|), sq_abs (F u)]
    _ = 18 * ((s.card:ℝ) * R^2 + ∑ u ∈ s, (F u)^2) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ 18 * ((s.card:ℝ) * R^2 + M * (R^2 * s.card*C)*(M*d+8)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right ps _) (by norm_num)
    _ = _ := by ring

#print axioms square_sum
#print axioms sparse
end
end BlueSparseSigns

