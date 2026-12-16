import Mathlib
open Finset
namespace BlueMirrorSignedFold
noncomputable section

def pref (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, f j

theorem abel (f w : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j * w j) =
      pref f n * w n +
      ∑ j ∈ range n, pref f (j+1) * (w j - w (j+1)) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have e : pref f (n+1) = pref f n + f n := sum_range_succ f n
    rw [sum_range_succ, ih, sum_range_succ (fun j => pref f (j+1) * (w j - w (j+1))), e]
    ring

theorem weighted (f w : ℕ → ℂ) (n : ℕ) (B V : ℝ) (hb : 0 ≤ B)
    (hp : ∀ k, k ≤ n → ‖pref f k‖ ≤ B)
    (hv : ‖w n‖ + ∑ j ∈ range n, ‖w j - w (j+1)‖ ≤ V) :
    ‖∑ j ∈ range n, f j * w j‖ ≤ B * V := by
  rw [abel]
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv hb))
  rw [mul_add, mul_sum, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (hp n le_rfl) (norm_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum ?_))
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hp (i+1) (mem_range.mp hi)) (norm_nonneg _)


open scoped ComplexConjugate

def term (z : ℂ) (i : ℕ) : ℂ := (z^(i+1) - (conj z)^(i+1)) / (↑i+1)
lemma dist (z : ℂ) (hz : ‖z‖ = 1) (i : ℕ) :
    ‖z^i - 1‖ ≤ i * ‖z-1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show z^i * z - 1 = z^i * (z-1) + (z^i-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
    linarith

lemma small (z : ℂ) (hz : ‖z‖ = 1) (i : ℕ) :
    ‖term z i‖ ≤ 2 * ‖z-1‖ := by
  have hc : ‖conj z‖ = 1 := by simpa using hz
  have he : ‖conj z-1‖ = ‖z-1‖ := by simpa using Complex.norm_conj (z-1)
  unfold term
  rw [norm_div, show ‖(↑i:ℂ)+1‖ = (i:ℝ)+1 by norm_cast]
  apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr
  have hb := dist (conj z) hc (i+1)
  rw [he,Nat.cast_succ] at hb
  have ha := dist z hz (i+1)
  rw [Nat.cast_succ] at ha
  have ht := norm_sub_le (z^(i+1)-1) ((conj z)^(i+1)-1)
  rw [sub_sub_sub_cancel_right] at ht
  linarith
lemma tail (z : ℂ) (hz : ‖z‖ = 1) (m n : ℕ) :
    ‖∑ j ∈ range n, z^(m+j+1) / ((↑(m+j):ℂ)+1)‖ * ‖z-1‖ ≤ 2 / ((m:ℝ)+1) := by
  let f (j : ℕ) := z^(m+j+1)*(z-1)
  let w (j : ℕ) : ℂ := ((↑(m+j):ℂ)+1)⁻¹
  have hp : ∀ k, k ≤ n → ‖pref f k‖ ≤ 2 := by
    intro k hk
    clear hk
    have h : pref f k = z^(m+k+1)-z^(m+1) := by
      induction k with
      | zero => simp [pref]
      | succ k ih =>
        rw [show pref f (k+1) = pref f k + f k from sum_range_succ f k, ih]
        unfold f
        rw [← Nat.add_assoc m k 1, pow_succ z (m+k+1)]
        ring
    rw [h]
    simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (z^(m+k+1)) (z^(m+1))
  let a (j : ℕ) : ℝ := ((↑(m+j):ℝ)+1)⁻¹
  have wa (j : ℕ) : w j = ↑(a j) := by simp [w,a]
  have hv : ‖w n‖ + ∑ j ∈ range n, ‖w j - w (j+1)‖ ≤ a 0 := by
    have he (j : ℕ) : ‖w j - w (j+1)‖ = a j - a (j+1) := by
      rw [wa, wa, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      apply sub_nonneg.mpr
      unfold a
      apply inv_anti₀ (by positivity)
      push_cast
      linarith
    simp_rw [he]
    rw [sum_range_sub', wa, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold a; positivity : 0 ≤ a n)]
    linarith
  have hh := weighted f w n 2 (a 0) (by norm_num) hp hv
  rw [← norm_mul, sum_mul, div_eq_mul_inv]
  convert hh using 2
  apply Finset.sum_congr rfl
  intro j _
  unfold f w
  rw [div_eq_mul_inv]
  ring

theorem cancellation (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖pref (term z) n‖ ≤ 6 := by
  by_cases h : z = 1
  · simp [pref,term,h]
  have hd : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let m := ⌊‖z-1‖⁻¹⌋₊
  have hm : (m:ℝ)*‖z-1‖ ≤ 1 := by
    rw [← le_div_iff₀ hd, one_div]
    exact Nat.floor_le (by positivity)
  have hsm (k : ℕ) (hk : k ≤ m) : ‖pref (term z) k‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => small z hz i)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ m) hd.le
    linarith
  by_cases hn : n ≤ m
  · exact (hsm n hn).trans (by norm_num)
  have hm' : 1 ≤ ((m:ℝ)+1)*‖z-1‖ := by
    rw [← div_le_iff₀ hd, one_div]
    exact (Nat.lt_floor_add_one _).le
  have ht (x : ℂ) (hx : ‖x‖ = 1) (hxd : ‖x-1‖ = ‖z-1‖) :
      ‖∑ j ∈ range (n-m), x^(m+j+1) / ((↑(m+j):ℂ)+1)‖ ≤ 2 := by
    have ha := tail x hx m (n-m)
    rw [hxd] at ha
    apply le_of_mul_le_mul_right (ha.trans ?_) hd
    rw [div_le_iff₀ (by positivity : (0:ℝ)< m+1)]
    linarith
  have he : ‖conj z-1‖ = ‖z-1‖ := by simpa using Complex.norm_conj (z-1)
  unfold pref
  rw [show n=m+(n-m) by omega]
  rw [sum_range_add]
  refine (norm_add_le _ _).trans (add_le_add (hsm m le_rfl) ?_ |>.trans (by norm_num : (2:ℝ)+4≤6))
  simp only [term,sub_div, sum_sub_distrib]
  exact (norm_sub_le _ _).trans (by linarith [ht z hz rfl, ht (conj z) (by simpa using hz) he])

theorem signedFold (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (w : ℕ → ℂ) :
    ‖∑ j ∈ range n, term z j * w j‖ ≤
    6 * (‖w n‖ + ∑ j ∈ range n, ‖w j-w (j+1)‖) :=
  weighted _ _ _ _ _ (by norm_num) (fun k _ => cancellation z hz k) le_rfl
end
end BlueMirrorSignedFold
#print axioms BlueMirrorSignedFold.signedFold

