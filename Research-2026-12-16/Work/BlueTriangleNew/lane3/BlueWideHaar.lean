import TriangleHaarFar
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueWide
noncomputable section

lemma fine_energy (N h : ℕ) (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C)
    (hh : 0 < h) (hn : h ≤ N) :
    energy raw N h ≤ 9*C*N*h*(1+Real.log (N/h:ℝ))^2 := by
  have j := from_integral C s
  rw [discrete_identity,min_eq_left hn]
  have b : (∑ i ∈ range (N+1-h), (err (i+h)-err i)^2) ≤
      C*N*h*(1+Real.log (N/h:ℝ))^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N+1-h ≤ N))
      (fun _ _ _ => sq_nonneg _)) (j _ _ hh hn)
  apply (add_le_add (from_J C hc j h) b).trans
  have low : (1:ℝ) ≤ N/h := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have a : (1:ℝ) ≤ 1 + Real.log (N/h:ℝ) := by linarith [Real.log_nonneg low]
  have b1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (h:ℝ) ≤ N)
    (show 0 ≤ C*h by positivity)
  have b2 := mul_le_mul_of_nonneg_left (one_le_pow₀ a (n:=2)) (show 0 ≤ C*N*h by positivity)
  linarith

lemma band_bound (N h : ℕ) (C : ℝ) (hc0 : 0 ≤ C) (s : SelbergInput C)
    (hh : 0 < h) (hn : h ≤ N) :
    |hband raw N h| ≤ 63*C*N*(1+Real.log (N/h:ℝ))^2 := by
  have hb (M : ℕ) (hm : M ≤ N) : |hc raw M h| ≤ 4*energy raw N h := by
    have p := (power_mono (haar raw h) hm).trans (power_haar raw N h)
    unfold hc
    linarith [cv_young (haar raw h) (haar raw h) M 1 (by norm_num)]
  have a := abs_le.mp (hb N le_rfl)
  have b := abs_le.mp (hb (N-h) (by omega))
  have c := abs_le.mp (hb (N-2*h) (by omega))
  unfold hband
  rw [abs_div,abs_of_pos (show (0:ℝ) < 12*h by positivity),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith [fine_energy N h C hc0 s hh hn]

lemma coarse_cost (N J L : ℕ) (C : ℝ) (hc0 : 0 ≤ C) (s : SelbergInput C)
    (hl : 2^L ≤ N) :
    |∑ k ∈ Ico J L, hband raw N (2^k)| ≤
      63*C*N*((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ Ico J L, 63*C*N*(1+Real.log ((N:ℝ)/2^J))^2 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      have le : 2^k ≤ N := (Nat.pow_le_pow_right (by decide) b.le).trans hl
      apply (band_bound N (2^k) C hc0 s (by positivity) le).trans
      push_cast
      have low : (1:ℝ) ≤ N/2^k := (one_le_div (by positivity)).mpr (by exact_mod_cast le)
      have high : (N:ℝ)/2^k ≤ N/2^J :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) a)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg low])
        (add_le_add le_rfl (Real.log_le_log (by linarith) high)) 2) (by positivity)
    _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul]; ring

def wide (N L J : ℕ) (S : ℕ → Finset ℕ) :=
  ∑ k ∈ range J, farHB N (cutoffH L) (2^k) S

lemma drop_cost (N L J B : ℕ) (S : ℕ → Finset ℕ)
    (ho : J ≤ L) (hs : ∀ m, (S m).card ≤ B) (budget : 2^J*B ≤ N) :
    |(∑ k ∈ range J, primeHBand N (cutoffH L) (2^k)) - wide N L J S| ≤
      7*N*(Real.log N)^2 := by
  unfold wide
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range J, 7*(2:ℝ)^k*B*(Real.log N)^2 := by
      refine sum_le_sum fun k hk => ?_
      have kl : k < L := lt_of_lt_of_le (mem_range.mp hk) ho
      have e : 2*2^k ≤ cutoffH L := by
        rw [cutoffH,ite_eq_right (show L ≠ 0 by omega)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) kl.le)
      simpa using farHB_cost N _ _ B S e (by positivity) hs
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul,← mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hb : (2:ℝ)^J*B ≤ N := by exact_mod_cast budget
      linarith [Nat.cast_nonneg (α:=ℝ) B]

theorem wide_transfer (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L J B : ℕ) (S : ℕ → Finset ℕ),
      3 ≤ N → admissible N L → J ≤ L → 2^J*B ≤ N → (∀ m, (S m).card ≤ B) →
      |tri N raw raw - wide N L J S| ≤
        K*N*(Real.log N)^2 + 63*C*N*((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 := by
  obtain ⟨D,hd,t⟩ := haar_transfer
  refine ⟨24+21888*C+288*D+7,by positivity,?_⟩
  intro N L J B S hn a ho budget hs
  have h1 : 1 ≤ 1+Real.log N := by linarith [log_lower N (by omega)]
  have hx : cutoffH L ≤ N := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n:=2)) (Nat.cast_nonneg (α:=ℝ) (cutoffH L))
    rw [one_mul] at this
    exact_mod_cast this.trans a.1
  have hl : 2^L ≤ N := by
    by_cases e : L = 0
    · simp only [e,pow_zero]; omega
    rw [cutoffH,ite_eq_right e] at hx
    omega
  have j := from_integral C s
  have hg := coarse_cost N J L C hc s hl
  have drop := drop_cost N L J B S ho hs budget
  have c := cubic_target N L hn (32*C*N^2) (by
    intro m hm
    apply (from_J C hc j (m+1)).trans
    have e : ((m+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show m+1 ≤ 2*N by omega)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) hc])
  have d := t N (cutoffH L) J (1+Real.log N) (32*C) h1 (by positivity) a.1
    (J_window N _ (by omega) hx C hc j) (J_window N N (by omega) le_rfl C hc j)
  have e := (abs_sum_le_sum_abs _ _).trans d
  rw [sum_sub_distrib] at e
  rw [← sum_range_add_sum_Ico _ ho] at c
  have m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho : (J:ℝ) ≤ L)
    (show 0 ≤ (24*(32*C)+16*D)*N*(1+Real.log N) from
      mul_nonneg (by positivity) (by linarith))
  have b := haar_log_cost N L (by omega) a C D hc hd
  rw [← mul_assoc (7:ℝ) (32*C) ((N:ℝ)^2)] at c
  rw [abs_le] at hg drop c e ⊢
  constructor <;> linarith only [hg.1,hg.2,c.1,c.2,e.1,e.2,drop.1,drop.2,b,m]

theorem wide_uniform (C A : ℝ) (hc : 0 ≤ C) (ha : 0 ≤ A) (s : SelbergInput C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L J G : ℕ),
      3 ≤ N → admissible N L → J ≤ L → 2^J*(2*G+1) ≤ N →
      ((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 ≤ A*(Real.log N)^2 →
      |tri N raw raw - wide N L J (fun m => zone m G (1,1))| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,t⟩ := wide_transfer C hc s
  refine ⟨K+63*C*A,by positivity,?_⟩
  intro N L J G hn a ho budget scale
  apply (t N L J _ _ hn a ho budget (fun m => zone_card m G (1,1) (by decide))).trans
  linarith [mul_le_mul_of_nonneg_left scale (show 0 ≤ 63*C*N by positivity)]

end
end TriangleSharp.BlueWide
#print axioms TriangleSharp.BlueWide.fine_energy
#print axioms TriangleSharp.BlueWide.band_bound
#print axioms TriangleSharp.BlueWide.coarse_cost
#print axioms TriangleSharp.BlueWide.drop_cost
#print axioms TriangleSharp.BlueWide.wide_transfer
#print axioms TriangleSharp.BlueWide.wide_uniform
