import BlueWeighted
open Finset
open scoped ArithmeticFunction.Moebius
namespace TriangleSpectrum
noncomputable section

lemma hs_up (n : ℕ) : hs n ≤ hs (n+1) := by
  rw [hs_step]; exact le_add_of_nonneg_right (by positivity)

lemma hs_budget (n : ℕ) (x C : ℝ) (hc : 0 ≤ C) (hx : x ≤ C * Real.sqrt ((n:ℝ)+1)) :
    x / ((n:ℝ)+1) ≤ 2*C*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
  have h : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  calc
    _ ≤ C * Real.sqrt ((n:ℝ)+1) / ((n:ℝ)+1) := by gcongr
    _ = C * (1/Real.sqrt ((n:ℝ)+1)) := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (root_step n) hc]

lemma hs_cube_bound (n : ℕ) : hs n ^ 3 ≤ 48 * Real.sqrt n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    have inc : hs (n+1)^3 - hs n^3 ≤ (3 * hs (n+1)^2) / ((n:ℝ)+1) := by
      rw [div_eq_mul_one_div, show 1/((n:ℝ)+1) = hs (n+1)-hs n by rw [hs_step]; ring]
      nlinarith [mul_nonneg (sq_nonneg (hs (n+1)-hs n))
        (show 0 ≤ 2*hs (n+1)+hs n by linarith [hs_nonneg n,hs_nonneg (n+1)])]
    have t := hs_sq_bound (n+1)
    rw [Nat.cast_succ] at t ⊢
    linarith [hs_budget n (3*hs (n+1)^2) 24 (by norm_num) (by linarith)]

lemma hs_four_bound (n : ℕ) : hs n ^ 4 ≤ 384 * Real.sqrt n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    have inc : hs (n+1)^4 - hs n^4 ≤ (4 * hs (n+1)^3) / ((n:ℝ)+1) := by
      rw [div_eq_mul_one_div, show 1/((n:ℝ)+1) = hs (n+1)-hs n by rw [hs_step]; ring]
      nlinarith [mul_nonneg (sq_nonneg (hs (n+1)-hs n))
        (show 0 ≤ 3*hs (n+1)^2+2*hs (n+1)*hs n+hs n^2 by
          have := hs_nonneg (n+1); have := hs_nonneg n; positivity)]
    have t := hs_cube_bound (n+1)
    rw [Nat.cast_succ] at t ⊢
    linarith [hs_budget n (4*hs (n+1)^3) 192 (by norm_num) (by linarith)]

lemma coeff_row_log (Q q : ℕ) (w : ℕ → ℝ) (hq : 0 < q)
    (hw : ∀ d ∈ Icc 1 Q, |w d| ≤ Real.log ((Q:ℝ)/d)) :
    ‖coeff Q w q‖ * q ≤ hs (Q/q)^2 := by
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
  rw [eq, sq]
  conv_rhs => rhs; unfold hs
  rw [mul_sum]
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
  have hlog : Real.log ((Q:ℝ)/↑(q*(i+1):ℕ)) ≤ hs (Q/q) := by
    have e1 := Nat.lt_mul_div_succ Q hq
    have hd : (0:ℝ) < ↑(q*(i+1):ℕ) := by positivity
    have ea : (Q:ℝ) / ↑(q*(i+1):ℕ) ≤ ↑(Q/q+1:ℕ) := by
      rw [div_le_iff₀ hd]
      have e2 : Q ≤ (Q/q+1)*(q*(i+1)) := by
        apply Nat.le_trans e1.le
        rw [mul_comm q (Q/q+1)]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right q (by omega))
      exact_mod_cast e2
    apply (Real.log_le_log (div_pos (by exact_mod_cast (show 0 < Q from Nat.lt_of_lt_of_le (Nat.mul_pos hq (Nat.succ_pos i)) (mem_Icc.mp mem).2)) hd) ea).trans
    simpa [hs, harmonic, one_div] using log_add_one_le_harmonic (Q/q)
  exact (hw _ mem).trans hlog



theorem spectrum_log_divisor (Q : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Icc 1 Q, |w d| ≤ Real.log ((Q:ℝ)/d)) : spectrum Q (coeff Q w) ≤ 768*Q := by
  unfold spectrum
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 384 * Real.sqrt ((Q/q:ℕ):ℝ) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_pow]
      apply (pow_le_pow_left₀ (by positivity) (coeff_row_log Q q w (mem_Icc.mp hq).1 hw) 2).trans
      rw [← pow_mul]
      exact hs_four_bound _
    _ ≤ _ := by rw [← mul_sum]; linarith [sum_roots Q]

def selbergW (Q d : ℕ) : ℝ := (μ d:ℝ) * Real.log ((Q:ℝ)/d)

theorem selberg_allowed (N h Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ h) (h3 : Q^3 ≤ N*h) :
    allowed N h Q (coeff Q (selbergW Q)) 768 := by
  refine ⟨h1,h2,h3,spectrum_log_divisor Q _ ?_⟩
  intro d hd
  obtain ⟨a,b⟩ := mem_Icc.mp hd
  have hl : 0 ≤ Real.log ((Q:ℝ)/d) := Real.log_nonneg
    ((one_le_div (by exact_mod_cast (show 0 < d by omega) : (0:ℝ) < d)).mpr (by exact_mod_cast b))
  rw [selbergW,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_left hl (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))

open TriangleSharp BlueCenteredPhysical

def lambdaR (Q n : ℕ) : ℝ := ∑ d ∈ (Icc 1 Q).filter (fun d => d ∣ n), selbergW Q d

def tailR (Q n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - lambdaR Q n

lemma haar_of_tail (Q h n : ℕ) (hn : 2*h ≤ n) :
    haar raw h n - (signal Q h (coeff Q (selbergW Q)) n).re = haar (tailR Q) h n := by
  rw [model_exact Q h n _ hn]
  simp only [divisor_model]
  rfl

theorem selberg_target (N L : ℕ) (Q : ℕ → ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (ok : ∀ k < L, 1 ≤ Q k ∧ Q k ≤ 2^k ∧ Q k ^ 3 ≤ N * 2^k) :
    |tri N raw raw - adjustedSum N L Q (fun k => coeff (Q k) (selbergW (Q k)))|
        ≤ (24+21888*C+288*(2*768))*N*(Real.log N)^2 := by
  apply spectral_target N L Q _ C 768 hn a hc (by norm_num) s
  intro k hk
  obtain ⟨x,y,z⟩ := ok k hk
  exact selberg_allowed _ _ _ x y z

end
end TriangleSpectrum
#print axioms TriangleSpectrum.selberg_allowed

#print axioms TriangleSpectrum.haar_of_tail
#print axioms TriangleSpectrum.selberg_target
