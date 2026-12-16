import BlueRatio
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def clipH (f : ℕ → ℝ) (X h i : ℕ) := if X < i then haar f h i else 0

lemma haar_offsets' (f : ℕ → ℝ) (h i : ℕ) (hi : 2*h ≤ i) :
    haar f h i = ∑ d ∈ range h, (f (i-d) - f (i-h-d)) := by
  rw [haar,box_offsets _ _ _ (by omega),box_offsets _ _ _ (by omega),sum_sub_distrib]

lemma edge_bound (N h i : ℕ) (hn : 16 ≤ N) (hi : 2*h ≤ i) (hiN : i ≤ N) :
    |haar (shellΛ N) h i| ≤ 2*h := by
  rw [haar_offsets' _ _ _ hi]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range h, (2:ℝ) := by
      refine sum_le_sum fun d _ => ?_
      apply (abs_sub _ _).trans
      linarith [shell_single N (i-d) hn (by omega), shell_single N (i-h-d) hn (by omega)]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

lemma normal_bound (N h i : ℕ) (hn : 16 ≤ N) (hh : h^2 ≤ N)
    (hi : N/2+2*h < i) (hiN : i ≤ N) :
    |haar (shellΛ N) h i - primeRatio N i * haar raw h i| ≤ 16 := by
  rw [haar_offsets' _ _ _ (by omega),haar_offsets' _ _ _ (by omega),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range h, (16:ℝ)*h/N := by
      refine sum_le_sum fun d hd => ?_
      have := mem_range.mp hd
      have a := abs_le.mp (log_inc N h i (i-d) hn (by omega) (by omega) hiN (by omega))
      have b := abs_le.mp (log_inc N h i (i-h-d) hn (by omega) (by omega) hiN (by omega))
      unfold raw
      simp only [div_eq_mul_inv] at a b ⊢
      rw [abs_le]; constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [show (h:ℝ)^2 ≤ N by exact_mod_cast hh]

lemma shell_square (N X h i : ℕ) (hn : 16 ≤ N) (hh : h^2 ≤ N)
    (hx : 2*h ≤ X) (hiN : i ≤ N) :
    clipH (shellΛ N) X h i ^2 ≤
      8/(Real.log N)^2 * rawClipped X h i ^2 + 512 +
        (if i ∈ Ioc (N/2) (N/2+2*h) then 4*(h:ℝ)^2 else 0) := by
  have lv : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have pos : 0 ≤ 8/(Real.log N)^2 * rawClipped X h i ^2 := by positivity
  by_cases t : X < i
  · rw [clipH,ite_eq_left t]
    by_cases u : N/2 < i
    · by_cases e : i ≤ N/2+2*h
      · rw [ite_eq_left (mem_Ioc.mpr ⟨u,e⟩)]
        have a := pow_le_pow_left₀ (abs_nonneg _) (edge_bound N h i hn (by omega) hiN) 2
        rw [sq_abs] at a
        linarith
      rw [ite_eq_right (by simp [e] : i ∉ Ioc (N/2) (N/2+2*h)),add_zero,
        rawClipped,ite_eq_left t]
      obtain ⟨a,_,_,b⟩ := primeRatio_spec N i hn u hiN
      have z : primeRatio N i ≤ 2/Real.log N := (le_div_iff₀ lv).mpr b
      have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a z 2) (sq_nonneg (haar raw h i))
      rw [div_pow] at v
      have w := pow_le_pow_left₀ (abs_nonneg _) (normal_bound N h i hn hh (by omega) hiN) 2
      rw [sq_abs] at w
      simp only [div_eq_mul_inv] at v ⊢
      linarith [sq_nonneg (haar (shellΛ N) h i - 2*primeRatio N i*haar raw h i)]
    · rw [haar_offsets' _ _ _ (by omega),sum_eq_zero (fun d hd => by
        simp [shellΛ,show ¬ N/2 < i-d by omega,show ¬ N/2 < i-h-d by omega])]
      norm_num; split <;> positivity
  · rw [clipH,ite_eq_right t]
    norm_num; split <;> positivity

theorem shell_energy (N X h : ℕ) (C : ℝ) (hn : 16 ≤ N) (hh : h^2 ≤ N) (hp : 0 < h)
    (hx : 2*h ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (clipH (shellΛ N) X h) N ≤ (1032+9216*C)*N*h := by
  have e : power2 (rawClipped X h) N ≤ 128*C*(1+Real.log N)^2*N*h := by
    have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
    rw [min_eq_left (by nlinarith : h ≤ N)] at j
    have p := BlueMobius.haar_step N X h
    have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
    linarith
  have f : (∑ i ∈ range (N+1), if i ∈ Ioc (N/2) (N/2+2*h) then 4*(h:ℝ)^2 else 0)
      ≤ 8*(N:ℝ)*h := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have a := card_le_card (show (range (N+1)).filter (fun i => i ∈ Ioc (N/2) (N/2+2*h)) ⊆
        Ioc (N/2) (N/2+2*h) from fun i hi => (mem_filter.mp hi).2)
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at a
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (by positivity : 0 ≤ 4*(h:ℝ)^2)).trans
    push_cast
    linarith [mul_le_mul_of_nonneg_right (show (h:ℝ)^2 ≤ N by exact_mod_cast hh)
      (Nat.cast_nonneg (α:=ℝ) h)]
  have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
  have g : 8/Real.log N^2 * power2 (rawClipped X h) N ≤ 9216*C*N*h := by
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 8/(Real.log N)^2)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have u := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log N)
      (by linarith [log_lower N (by omega)] : 1+Real.log N ≤ 3*Real.log N) 2
    linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ C*N*h by positivity)]
  apply (sum_le_sum (s:=range (N+1)) (fun i hi => shell_square N X h i hn hh hx
    (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold power2 at g
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have n2 : (1:ℝ) ≤ h := by exact_mod_cast hp
  nlinarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.shell_energy
