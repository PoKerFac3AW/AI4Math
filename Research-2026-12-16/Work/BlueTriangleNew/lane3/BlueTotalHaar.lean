import TriangleHaarFar
open Finset
namespace TriangleSharp.BlueTotal
noncomputable section

def coin (R k : ℕ) : ℝ := min 6 ((R:ℝ) / 2^k)
def pay (R k : ℕ) : ℝ := 2*(coin R k - coin R (k+1))

lemma pay_nn (R k : ℕ) : 0 ≤ pay R k := by
  unfold pay coin
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))

lemma pay_exact (R k : ℕ) (hr : R ≤ 6*2^k) : pay R k = (R:ℝ)/2^k := by
  have q : (R:ℝ)/2^k ≤ 6 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hr)
  have z : (R:ℝ)/2^(k+1) ≤ 6 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))).trans q
  unfold pay coin
  rw [min_eq_right q,min_eq_right z,pow_succ]
  field_simp; ring

lemma pay_total (R J : ℕ) : (∑ k ∈ range J, pay R k) ≤ 12 := by
  simp only [pay,← mul_sum,sum_range_sub']
  have a : coin R 0 ≤ 6 := min_le_left _ _
  have b : 0 ≤ coin R J := le_min (by norm_num) (by positivity)
  linarith

def hits (M h m : ℕ) := (range (2*h) ×ˢ range (2*h)).filter (fun de => de.1 + de.2 + m = M)

lemma count_hits (N M k m : ℕ) (hm : M ≤ N) (hm' : N ≤ M+2*2^k) :
    ((hits M (2^k) m).card:ℝ) ≤ (2:ℝ)^k * pay (N-m+1) k := by
  have hx (p : ℕ × ℕ) (hp : p ∈ hits M (2^k) m) :
      p.1 < 2*2^k ∧ p.2 < 2*2^k ∧ p.1 + p.2 + m = M := by
    simp only [hits,mem_filter,mem_product,mem_range] at hp
    exact ⟨hp.1.1,hp.1.2,hp.2⟩
  by_cases he : (hits M (2^k) m).Nonempty
  · obtain ⟨p,hp⟩ := he
    have := hx p hp
    have b : (hits M (2^k) m).card ≤ (range (N-m+1)).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro t ht; have := hx t ht; simp only [mem_coe,mem_range]; omega
      · intro t ht u hu e; have b := hx t ht; have c := hx u hu
        exact Prod.ext e (by omega)
    rw [card_range] at b
    rw [pay_exact _ _ (by omega),mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast b
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (pay_nn _ _)

lemma strip_term (N X M h d e : ℕ) (S : ℕ → Finset ℕ) (hd : d < X) (he : e < X)
    (hm : M ≤ N) :
    |(∑ i ∈ active X M, tap X h i d * tap X h (M-i) e) -
      ∑ i ∈ active X M \ strip X M d e S, tap X h i d * tap X h (M-i) e| ≤
    ∑ m ∈ range (N+1), if d+e+m=M then ((S m).card:ℝ)*(Real.log N)^2 else 0 := by
  have sub : strip X M d e S ⊆ active X M := filter_subset _ _
  rw [← sum_sdiff sub,add_sub_cancel_left]
  by_cases hne : (strip X M d e S).Nonempty
  · obtain ⟨j,hj⟩ := hne
    have hact := (mem_filter.mp (mem_filter.mp hj).1).2
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ strip X M d e S, (Real.log N)^2 := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a,b,c⟩ := mem_filter.mp (mem_filter.mp hi).1
        have r := tap_bound X h i d N b hd (by have := mem_range.mp a; omega)
        rw [abs_mul,sq]
        exact mul_le_mul r (tap_bound X h (M-i) e N c he (by omega))
          (abs_nonneg _) ((abs_nonneg _).trans r)
      _ ≤ ((S (M-d-e)).card:ℝ)*(Real.log N)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (strip_card _ _ _ _ S hd)) (sq_nonneg _)
      _ ≤ _ := by
        apply le_trans _ (single_le_sum (f:=fun m : ℕ =>
          if d+e+m=M then ((S m).card:ℝ)*(Real.log N)^2 else 0)
          (fun i _ => by split <;> positivity) (mem_range.mpr (by omega : M-d-e < N+1)))
        rw [ite_eq_left (by omega)]
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,abs_zero]
    exact sum_nonneg fun i _ => by split <;> positivity

def bill (N k : ℕ) (S : ℕ → Finset ℕ) :=
  ∑ m ∈ range (N+1), pay (N-m+1) k * (((S m).card:ℝ)*(Real.log N)^2)

lemma one_shift (N X M k : ℕ) (S : ℕ → Finset ℕ) (hh : 2*2^k ≤ X)
    (hm : M ≤ N) (hm' : N ≤ M + 2*2^k) :
    |kp X M (2^k) - away X M (2^k) S| ≤ (2:ℝ)^k * bill N k S := by
  rw [expand_kp X M _ hh,away]
  conv_lhs =>
    arg 1
    lhs
    rw [← sum_product']
  conv_lhs =>
    arg 1
    rhs
    rw [← sum_product']
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ de ∈ range (2*2^k) ×ˢ range (2*2^k), ∑ m ∈ range (N+1),
        if de.1+de.2+m=M then ((S m).card:ℝ)*(Real.log N)^2 else 0 := by
      refine sum_le_sum fun de hde => ?_
      simp only [mem_product,mem_range] at hde
      exact strip_term N X M _ de.1 de.2 S (by omega) (by omega) hm
    _ ≤ _ := by
      rw [sum_comm,bill,mul_sum]
      refine sum_le_sum fun m hm0 => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc ((2:ℝ)^k)]
      exact mul_le_mul_of_nonneg_right (count_hits N M k m hm hm') (show 0 ≤ ((S m).card:ℝ)*(Real.log N)^2 by positivity)

lemma one_layer (N X k : ℕ) (S : ℕ → Finset ℕ) (hh : 2*2^k ≤ X) :
    |primeHBand N X (2^k) - farHB N X (2^k) S| ≤ (7/4:ℝ) * bill N k S := by
  have a := abs_le.mp (one_shift N X N k S hh le_rfl (by omega))
  have b := abs_le.mp (one_shift N X (N-2^k) k S hh (by omega) (by omega))
  have c := abs_le.mp (one_shift N X (N-2*2^k) k S hh (by omega) (by omega))
  unfold primeHBand farHB
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 12*((2^k:ℕ):ℝ)),
    div_le_iff₀ (by positivity),abs_le]
  push_cast
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem adaptive (N X J : ℕ) (S : ℕ → Finset ℕ) (hh : ∀ k < J, 2*2^k ≤ X) :
    (∑ k ∈ range J, |primeHBand N X (2^k) - farHB N X (2^k) S|) ≤
      21 * (∑ m ∈ range (N+1), ((S m).card:ℝ)) * (Real.log N)^2 := by
  apply (sum_le_sum (fun k hk => one_layer N X k S (hh k (mem_range.mp hk)))).trans
  rw [← mul_sum]
  unfold bill
  rw [sum_comm]
  calc
    _ ≤ 7/4 * ∑ m ∈ range (N+1), 12 * (((S m).card:ℝ)*(Real.log N)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun m hm => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (pay_total _ _) (by positivity)
    _ = _ := by rw [← mul_sum,← sum_mul]; ring

end
end TriangleSharp.BlueTotal
#print axioms TriangleSharp.BlueTotal.pay_total
#print axioms TriangleSharp.BlueTotal.count_hits
#print axioms TriangleSharp.BlueTotal.strip_term
#print axioms TriangleSharp.BlueTotal.one_shift
#print axioms TriangleSharp.BlueTotal.one_layer
#print axioms TriangleSharp.BlueTotal.adaptive
