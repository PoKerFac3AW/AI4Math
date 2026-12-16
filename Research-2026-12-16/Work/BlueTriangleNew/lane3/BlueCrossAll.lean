import BlueCrossJump
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueCross
noncomputable section
set_option maxHeartbeats 440000

lemma short_energy (N h : ℕ) (hn : 2 ≤ N) :
    power2 (haar (core 0) h) N ≤ 40*N*Real.log N*h^2 := by
  have b : (∑ a ∈ Icc 1 N, core 0 a ^ 2) ≤ 10*N*Real.log N := by
    have hp := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
    unfold Chebyshev.psi at hp
    rw [Nat.floor_natCast, show Ioc 0 N = Icc 1 N by ext n; simp; omega] at hp
    have hlog := log_lower N hn
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    calc
      _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * ArithmeticFunction.vonMangoldt a + 1) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hal,hah⟩ := mem_Icc.mp ha
        have h1 : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
        have h2 : ArithmeticFunction.vonMangoldt a ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log h1 (by exact_mod_cast hah))
        have h0 := ArithmeticFunction.vonMangoldt_nonneg (n:=a)
        unfold core
        split <;> nlinarith
      _ = Real.log N * (∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a) + N := by
        rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Icc]
        simp
      _ ≤ Real.log N * ((Real.log 4 + 4)*N) + N := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left hp (by linarith)) _
      _ ≤ 10*N*Real.log N := by
        have hl := mul_le_mul_of_nonneg_right h4 (show 0≤(N:ℝ)*Real.log N from mul_nonneg (by positivity) (by linarith))
        nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) N)]
  apply (power_haar _ _ _).trans
  have e := (trivE (core 0) N h).trans (mul_le_mul_of_nonneg_left
    ((diag_bound _ _ _).trans (mul_le_mul_of_nonneg_left b (by positivity))) (by positivity))
  linarith only [e]

lemma short_strip (N M X h : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) :
    stripMass X M h ≤ 40*N*Real.log N*h^2 := by
  apply le_trans _ (short_energy N h hn)
  apply le_trans _ (show (∑ i ∈ event X M h, keepH X h i ^ 2) ≤ power2 (haar (core 0) h) N by
    apply le_trans (b:=power2 (keepH X h) N)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      exact fun i hi => mem_range.mpr ((mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1).trans_le (by omega))
    · refine sum_le_sum fun i _ => ?_
      unfold keepH
      split <;> simp [sq_nonneg])
  unfold stripMass
  have rev : (∑ i ∈ event X M h, keepH X h (M-i)^2) =
      ∑ i ∈ event X M h, keepH X h i ^2 := by
    have r (i : ℕ) (hi : i ∈ event X M h) : M-(M-i)=i := by
      have p := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      omega
    apply sum_bij (fun i _ => M-i)
    · exact fun i hi => reflected X M h i hi
    · intro i hi j hj e; rw [← r i hi,← r j hj,e]
    · exact fun i hi => ⟨M-i,reflected _ _ _ _ hi,r i hi⟩
    · intros; rfl
  have p : (∑ i ∈ event X M h, 2*|keepH X h i*keepH X h (M-i)|) ≤
      ∑ i ∈ event X M h, (keepH X h i ^2 + keepH X h (M-i)^2) := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have q := sq_nonneg (|keepH X h i| - |keepH X h (M-i)|)
    rw [sub_sq,sq_abs,sq_abs] at q
    linarith only [q]
  rw [← mul_sum,sum_add_distrib,rev] at p
  linarith only [p]


theorem RH_cross_all (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X J : ℕ), 2 ≤ N → 2*2^J ≤ X →
      (∑ k ∈ range J, jumpsHB N X (2^k)) ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,t⟩ := RH_cross_tail rh
  refine ⟨K+280,by positivity,?_⟩
  intro N X J hn hx
  have hl : 0 ≤ Real.log N := by linarith [log_lower N hn]
  have e : ∃ r : ℕ, 0 < r ∧ Real.log N ≤ (2:ℝ)^r := by
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (Real.log N) (show (1:ℝ)<2 by norm_num)
    exact ⟨s+1,by omega,hs.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  let r := Nat.find e
  obtain ⟨a,b⟩ := show 0 < r ∧ Real.log N ≤ (2:ℝ)^r from Nat.find_spec e
  have c : (2:ℝ)^r ≤ 4*Real.log N := by
    by_cases q : r = 1
    · rw [q,pow_one]; linarith [log_lower N hn]
    have w : ¬ (0 < r-1 ∧ Real.log N ≤ (2:ℝ)^(r-1)) :=
      Nat.find_min e (show r-1 < r by omega)
    have z : (2:ℝ)^(r-1) < Real.log N := not_le.mp (fun m => w ⟨by omega,m⟩)
    rw [show r=r-1+1 by omega,pow_succ]; linarith
  have d : (∑ k ∈ range (min r J), jumpsHB N X (2^k)) ≤ 280*N*(Real.log N)^2 := by
    calc
      _ ≤ ∑ k ∈ range (min r J), (2:ℝ)^k*(70*N*Real.log N) := by
        refine sum_le_sum fun k _ => ?_
        unfold jumpsHB
        rw [div_le_iff₀ (by positivity)]
        have x := short_strip N N X (2^k) hn le_rfl
        have y := short_strip N (N-2^k) X (2^k) hn (Nat.sub_le _ _)
        have z := short_strip N (N-2*2^k) X (2^k) hn (Nat.sub_le _ _)
        push_cast at x y z ⊢
        linarith only [x,y,z]
      _ ≤ _ := by
        rw [← sum_mul,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
        have h := (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (min_le_left r J)).trans c
        apply le_trans (b:=4*Real.log N*(70*N*Real.log N))
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [h]
        · exact le_of_eq (by ring)
  by_cases q : r ≤ J
  · rw [min_eq_left q] at d
    rw [← sum_range_add_sum_Ico _ q]
    linarith only [d,t N X J r hn a b q hx]
  · rw [min_eq_right (by omega : J ≤ r)] at d
    linarith only [d,show 0 ≤ K*N*(Real.log N)^2 by positivity]

end
end TriangleSharp.BlueCross
#print axioms TriangleSharp.BlueCross.RH_cross_all