import BlueRatDivisor
import TriangleSpectralTarget
open Finset
namespace TriangleSpectrum
noncomputable section

def hs (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i:ℝ)+1)

lemma hs_step (n : ℕ) : hs (n+1) = hs n + 1 / ((n:ℝ)+1) := by
  unfold hs
  rw [sum_range_succ]

lemma hs_nonneg (n : ℕ) : 0 ≤ hs n := by
  exact sum_nonneg fun i _ => by positivity

lemma root_step (n : ℕ) :
    1 / Real.sqrt ((n:ℝ)+1) ≤ 2 * (Real.sqrt ((n:ℝ)+1) - Real.sqrt n) := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hu : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  rw [div_le_iff₀ hu]
  have t := sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)
  nlinarith [Real.sq_sqrt hn, Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]

lemma hs_bound (n : ℕ) : hs n ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [hs_step,Nat.cast_succ]
    have h : 1 / ((n:ℝ)+1) ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),Nat.cast_nonneg (α:=ℝ) n]
    linarith [root_step n]

lemma hs_sq_bound (n : ℕ) : hs n ^ 2 ≤ 8 * Real.sqrt n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    have hb := hs_bound (n+1)
    rw [Nat.cast_succ] at hb
    have inc : hs (n+1)^2 - hs n^2 ≤ 2 * hs (n+1) / ((n:ℝ)+1) := by
      rw [hs_step,div_eq_mul_one_div (2 * _)]
      nlinarith [sq_nonneg (1 / ((n:ℝ)+1))]
    have s : 2 * hs (n+1) / ((n:ℝ)+1) ≤ 4 * (1 / Real.sqrt ((n:ℝ)+1)) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
      calc
        _ ≤ 2 * (2 * Real.sqrt ((n:ℝ)+1)) := by linarith
        _ = _ := by
          have h : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
          field_simp
          nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]
    rw [Nat.cast_succ]
    linarith [root_step n]

lemma sum_roots (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, Real.sqrt ((Q/q:ℕ):ℝ)) ≤ 2*(Q:ℝ) := by
  rw [show Icc 1 Q = (range Q).image Nat.succ by
        ext i; simp only [mem_Icc,mem_image,mem_range]
        constructor
        · intro hi; exact ⟨i-1, by omega, by omega⟩
        · rintro ⟨j,hj,rfl⟩; omega,
      sum_image (fun i _ j _ h => Nat.succ.inj h)]
  calc
    _ ≤ ∑ i ∈ range Q, Real.sqrt Q * (2*(Real.sqrt (↑(i+1:ℕ)) - Real.sqrt i)) := by
      refine sum_le_sum fun i _ => ?_
      have e : ((Q/i.succ:ℕ):ℝ) ≤ (Q:ℝ) / i.succ := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < i.succ)]
        exact_mod_cast Nat.div_mul_le_self Q i.succ
      apply (Real.sqrt_le_sqrt e).trans
      rw [Real.sqrt_div (by positivity),div_eq_mul_one_div, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left (root_step i) (by positivity)
    _ = 2*(Q:ℝ) := by
      rw [← mul_sum,← mul_sum,sum_range_sub (fun i : ℕ => Real.sqrt i)]
      simp only [Nat.cast_zero,Real.sqrt_zero,sub_zero]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) Q)]

lemma coeff_row (Q q : ℕ) (w : ℕ → ℝ) (hq : 0 < q)
    (hw : ∀ d ∈ Icc 1 Q, |w d| ≤ 1) :
    ‖coeff Q w q‖ * q ≤ hs (Q/q) := by
  have eq : coeff Q w q = ∑ i ∈ range (Q/q), (w (q*(i+1)):ℂ) / ↑(q*(i+1):ℕ) := by
    unfold coeff
    rw [← sum_filter]
    symm
    apply sum_bij (fun i _ => q*(i+1))
    · intro i hi
      have t := (Nat.le_div_iff_mul_le hq).mp (Nat.succ_le_of_lt (mem_range.mp hi))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq (by omega),by simpa [mul_comm] using t⟩,dvd_mul_right _ _⟩
    · intro i _ j _ h
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq h)
    · intro d hd
      obtain ⟨hd,⟨k,rfl⟩⟩ := mem_filter.mp hd
      obtain ⟨a,b⟩ := mem_Icc.mp hd
      cases k with
      | zero => simp at a
      | succ k =>
        refine ⟨k,mem_range.mpr ?_,rfl⟩
        exact Nat.le_div_iff_mul_le hq |>.mpr (by simpa [mul_comm] using b)
    · intros; rfl
  rw [eq,hs]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ q)).trans
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have e := (Nat.le_div_iff_mul_le hq).mp (Nat.succ_le_of_lt (mem_range.mp hi))
  have mem : q * (i+1) ∈ Icc 1 Q :=
    mem_Icc.mpr ⟨Nat.mul_pos hq (by omega),by simpa [mul_comm] using e⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hq' : (0:ℝ)<q := by positivity
  have hi' : (0:ℝ) < i+1 := by positivity
  field_simp
  exact hw _ mem

theorem spectrum_bounded_divisor (Q : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Icc 1 Q, |w d| ≤ 1) : spectrum Q (coeff Q w) ≤ 16*Q := by
  unfold spectrum
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 8 * Real.sqrt ((Q/q:ℕ):ℝ) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) (coeff_row Q q w (mem_Icc.mp hq).1 hw) 2).trans
        (hs_sq_bound _)
    _ ≤ _ := by rw [← mul_sum]; linarith [sum_roots Q]

theorem bounded_divisor_allowed (N h Q : ℕ) (w : ℕ → ℝ)
    (h1 : 1 ≤ Q) (h2 : Q ≤ h) (h3 : Q^3 ≤ N*h)
    (hw : ∀ d ∈ Icc 1 Q, |w d| ≤ 1) :
    allowed N h Q (coeff Q w) 16 :=
  ⟨h1,h2,h3,spectrum_bounded_divisor Q w hw⟩

end
end TriangleSpectrum
#print axioms TriangleSpectrum.spectrum_bounded_divisor
