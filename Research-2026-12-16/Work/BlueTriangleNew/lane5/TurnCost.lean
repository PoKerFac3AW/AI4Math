import Turn
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 600000

lemma short_cost (N h : ℕ) (hn : 2 ≤ N) (hh : 0 < h) (hs : h ≤ N)
    (C : ℝ) (hc : 0 < C) (s : SelbergInput C) :
    |band N h - turn N h| ≤ 4704*C*N*Real.log N := by
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  have b : 1+Real.log (↑(3*N:ℕ):ℝ) ≤ 7*Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have nn : 1 ≤ (↑(3*N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*N by omega)
  have z := J_window (3*N) (N+2*h) (by omega) (by omega) C hc.le (from_integral C s) h
  rw [min_eq_left (by omega : h ≤ N+2*h)] at z
  apply le_of_mul_le_mul_left _ lp
  apply (turn_cost N h hn hh).trans
  rw [div_le_iff₀ (by positivity)]
  apply z.trans
  have q : (↑(N+2*h:ℕ):ℝ) ≤ 3*N := by exact_mod_cast (show N+2*h ≤ 3*N by omega)
  have v := Real.log_nonneg nn
  apply (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) b 2) (by positivity : (0:ℝ) ≤ 32*C))
    q (by positivity) (by positivity)) (Nat.cast_nonneg (α:=ℝ) h)).trans
  exact le_of_eq (by ring)

theorem aligned_total (N : ℕ) (hn : 2 ≤ N)
    (C : ℝ) (hc : 0 < C) (s : SelbergInput C) :
    (∑ k ∈ range (Nat.clog 2 N), |band N (2^k) - turn N (2^k)|) ≤
      28224*C*N*(Real.log N)^2 := by
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  calc
    _ ≤ ∑ _k ∈ range (Nat.clog 2 N), 4704*C*N*Real.log N := by
      refine sum_le_sum fun k hk => short_cost _ _ hn (by positivity) ?_ _ hc s
      have e := mem_range.mp hk
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ Nat.clog 2 N - 1 by omega)).trans
        (Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)).le
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have z : (Nat.clog 2 N:ℝ) ≤ 6*Real.log N := by linarith [layers N hn]
      exact (mul_le_mul_of_nonneg_right z (by positivity)).trans (le_of_eq (by ring))

lemma initial (N : ℕ) (hn : 2 ≤ N) :
    |tri N raw raw - mean N 1| ≤ 60*N*(Real.log N)^2 := by
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  have e := accum_step (N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at e
  have z : tri N raw raw - mean N 1 = -line raw (N+1)/2 := by
    unfold mean
    rw [accum_step,step]
    push_cast
    linarith
  rw [z,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_of_nonneg_right (diag_line (N+1) (2*N) (by omega) (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  have b : Real.log 2 + Real.log N ≤ 3*Real.log N := by linarith [Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right l (show 0 ≤ N*Real.log N by positivity)]

lemma final_scale (N : ℕ) (hn : 2 ≤ N) (C : ℝ) (hc : 0 < C)
    (cr : ∀ m : ℕ, (∑ i ∈ range m, (Chebyshev.psi (i:ℝ)-(i:ℝ))^2) ≤ C*m^2) :
    |mean N (2^(Nat.clog 2 N))| ≤ 32*C*N*(Real.log N)^2 := by
  let h := 2^(Nat.clog 2 N)
  have nh : N ≤ h := Nat.le_pow_clog (by decide) N
  have b : h ≤ 2*N := by
    have y : 2^(Nat.clog 2 N-1) < N := Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)
    calc
      _ ≤ 2^(Nat.clog 2 N - 1+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_succ]; omega
  apply (coarse N h nh).trans
  rw [coarse_psi,div_le_iff₀ (by positivity)]
  apply (cr _).trans
  have r : (↑(N+h+1:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show N+h+1 ≤ 4*N by omega)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 2) hc.le).trans
  have t : (1:ℝ) ≤ 4*(Real.log N)^2 := by nlinarith [log_lower N hn]
  have d : (N:ℝ) ≤ h := by exact_mod_cast nh
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ C*N*(h:ℝ) by positivity),
    mul_le_mul_of_nonneg_left d (show 0 ≤ C*N by positivity)]
end
end TriangleSharp.BlueTurn
#print axioms TriangleSharp.BlueTurn.aligned_total
#print axioms TriangleSharp.BlueTurn.initial
#print axioms TriangleSharp.BlueTurn.final_scale
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 600000

lemma row_abs (N h : ℕ) (hn : 2 ≤ N) (hh : 0 < h) :
    Real.log N * ((∑ i ∈ range (N+2*h+1), |det (N+2*h) h i - keep N h i|)/(4*h)) ≤
      energy raw (N+2*h) h / h := by
  have a : Real.log N * (∑ i ∈ range (N+2*h+1), |det (N+2*h) h i - keep N h i|) ≤
      4*energy raw (N+2*h) h := by
    rw [mul_sum]
    apply le_trans _ (size_total _ _)
    refine sum_le_sum fun i _ => ?_
    unfold keep
    split
    · simpa using ‹Real.log N * |det (N+2*h) h i| ≤ size (N+2*h) h i›
    · simp only [sub_self,abs_zero,mul_zero]
      unfold size; positivity
  rw [←mul_div_assoc]
  field_simp
  linarith

lemma all_short_cost (N h : ℕ) (hn : 2 ≤ N) (hh : 0 < h) (hs : h ≤ N)
    (C : ℝ) (hc : 0 < C) (s : SelbergInput C) :
    ((∑ i ∈ range (N+2*h+1), |det (N+2*h) h i - keep N h i|)/(4*h)) ≤ 4704*C*N*Real.log N := by
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  have b : 1+Real.log (↑(3*N:ℕ):ℝ) ≤ 7*Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have nn : 1 ≤ (↑(3*N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*N by omega)
  have z := J_window (3*N) (N+2*h) (by omega) (by omega) C hc.le (from_integral C s) h
  rw [min_eq_left (by omega : h ≤ N+2*h)] at z
  apply le_of_mul_le_mul_left _ lp
  apply (row_abs N h hn hh).trans
  rw [div_le_iff₀ (by positivity)]
  apply z.trans
  have q : (↑(N+2*h:ℕ):ℝ) ≤ 3*N := by exact_mod_cast (show N+2*h ≤ 3*N by omega)
  have v := Real.log_nonneg nn
  apply (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) b 2) (by positivity : (0:ℝ) ≤ 32*C))
    q (by positivity) (by positivity)) (Nat.cast_nonneg (α:=ℝ) h)).trans
  exact le_of_eq (by ring)

theorem total_absolute (N : ℕ) (hn : 2 ≤ N)
    (C : ℝ) (hc : 0 < C) (s : SelbergInput C) :
    (∑ k ∈ range (Nat.clog 2 N), ((∑ i ∈ range (N+2*2^k+1), |det (N+2*2^k) (2^k) i - keep N (2^k) i|)/(4*(↑(2^k:ℕ):ℝ)))) ≤
      28224*C*N*(Real.log N)^2 := by
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  calc
    _ ≤ ∑ _k ∈ range (Nat.clog 2 N), 4704*C*N*Real.log N := by
      refine sum_le_sum fun k hk => all_short_cost _ _ hn (by positivity) ?_ _ hc s
      have e := mem_range.mp hk
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ Nat.clog 2 N - 1 by omega)).trans
        (Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)).le
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have z : (Nat.clog 2 N:ℝ) ≤ 6*Real.log N := by linarith [layers N hn]
      exact (mul_le_mul_of_nonneg_right z (by positivity)).trans (le_of_eq (by ring))

lemma aligned {a b c d r L : ℝ}
    (h : L^2*((a-r*c)^2+(b-r*d)^2) ≤ a^2+b^2) :
    L*|a*d-b*c| ≤ a^2+b^2+(c^2+d^2) := by
  have e : (L*|a*d-b*c|)^2 + (L*((a-r*c)*c+(b-r*d)*d))^2 =
      L^2*((a-r*c)^2+(b-r*d)^2)*(c^2+d^2) := by rw [mul_pow,sq_abs]; ring
  have g : (L*|a*d-b*c|)^2 ≤ (a^2+b^2+(c^2+d^2))^2 := by
    apply le_trans (b:=(a^2+b^2)*(c^2+d^2))
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (e.le.trans
        (mul_le_mul_of_nonneg_right h (by positivity)))
    · rw [sq (a^2+b^2+(c^2+d^2))]
      exact mul_le_mul (le_add_of_nonneg_right (show 0 ≤ c^2+d^2 by positivity)) (le_add_of_nonneg_left (show 0 ≤ a^2+b^2 by positivity))
        (by positivity) (by positivity)
  nlinarith [show 0 ≤ a^2+b^2+(c^2+d^2) by positivity]

lemma kept_zero (N h i : ℕ) (r : ℝ)
    (e : (Real.log N)^2*((left h i-r*right h (N+2*h-i))^2+
        (right h i-r*left h (N+2*h-i))^2) ≤ (left h i)^2+(right h i)^2) :
    keep N h i = 0 := ite_eq_left (aligned e)

def TurnBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → |signed N| ≤ K*N*(Real.log N)^2

theorem RH_turn_error (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → |tri N raw raw - signed N| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,cr⟩ := GoldbachShortInterval.RH_discrete_cramer rh
  refine ⟨60+28224*C+32*D,by positivity,?_⟩
  intro N hn
  have t := (abs_sum_le_sum_abs _ _).trans (aligned_total N hn C hc s)
  rw [sum_sub_distrib] at t
  have e := cascade N 1 (Nat.clog 2 N)
  simp only [mul_one] at e
  have p := abs_le.mp (initial N hn)
  have q := abs_le.mp (final_scale N hn D hd cr)
  have u := abs_le.mp t
  unfold signed
  rw [abs_le]
  constructor <;> linarith

theorem RH_turn_iff (rh : RiemannHypothesis) : SharpBound ↔ TurnBound := by
  obtain ⟨K,hk,p⟩ := RH_turn_error rh
  constructor
  · rintro ⟨C,hc,g⟩
    refine ⟨K+C,by positivity,?_⟩
    intro N hn
    have b := abs_le.mp (p N hn)
    have a := abs_le.mp (g N hn)
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨C,hc,g⟩
    refine ⟨K+C,by positivity,?_⟩
    intro N hn
    have b := abs_le.mp (p N hn)
    have a := abs_le.mp (g N hn)
    rw [abs_le]; constructor <;> linarith

theorem RH_turn_exact :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → TurnBound) :=
  ⟨fun h rh => (RH_turn_iff rh).mp (h rh),fun h rh => (RH_turn_iff rh).mpr (h rh)⟩
end
end TriangleSharp.BlueTurn
#print axioms TriangleSharp.BlueTurn.kept_zero
#print axioms TriangleSharp.BlueTurn.RH_turn_error
#print axioms TriangleSharp.BlueTurn.RH_turn_exact
#print axioms TriangleSharp.BlueTurn.total_absolute
