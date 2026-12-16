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


open Finset ArithmeticFunction BlueCenteredPhysical
namespace TriangleSharp.BluePrimeGap
noncomputable section

def centers (N H : ℕ) := Icc (N/2-2*H) (N/2+2*H)
def primeBox (N G i : ℕ) := (Ioc (i-2*G) i).filter fun p => p.Prime ∧ N ≤ p^2
def near (N H G m : ℕ) := (Ioc 0 (m-1)).filter fun p =>
    N ≤ m+3*H ∧ p ≤ m-p+G ∧ m-p ≤ p+G ∧ p.Prime ∧ (m-p).Prime

lemma count_box (N H G : ℕ) (hn : 16 ≤ N) (hh : 8*H ≤ N) (hg : G ≤ H) :
    (∑ m ∈ range (N+1), (near N H G m).card)*G ≤
      ∑ i ∈ centers N H, (primeBox N G i).card^2 := by
  let A := (range (N+1)).sigma (near N H G)
  let B := (centers N H).sigma (fun i => primeBox N G i ×ˢ primeBox N G i)
  have inj : (A ×ˢ range G).card ≤ B.card := by
    let f : ((Σ _ : ℕ, ℕ) × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
      fun x => ⟨max x.1.2 (x.1.1-x.1.2) + x.2, x.1.2, x.1.1-x.1.2⟩
    apply card_le_card_of_injOn f
    · rintro ⟨⟨m,p⟩,j⟩ hx
      simp only [A,mem_coe,mem_product,mem_sigma,mem_range,near,mem_filter,mem_Ioc] at hx
      obtain ⟨⟨hm,⟨⟨a,b⟩,c,d,e,hp,hq⟩⟩,hj⟩ := hx
      have high (v : ℕ) (h : N ≤ 4*v) : N ≤ v^2 := by
        have : 4 ≤ v := by omega
        nlinarith
      simp only [B,mem_coe,f,mem_sigma,mem_product,centers,mem_Icc,primeBox,mem_filter,mem_Ioc]
      exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,by omega⟩,hp,high p (by omega)⟩,
        ⟨by omega,by omega⟩,hq,high (m-p) (by omega)⟩
    · rintro ⟨⟨m,p⟩,j⟩ hx ⟨⟨n,q⟩,k⟩ hy e
      simp only [A,mem_coe,mem_product,mem_sigma,mem_range,near,mem_filter,mem_Ioc] at hx hy
      have a := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.1) e
      have b := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.2.1) e
      have c := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.2.2) e
      change p=q at b
      change m-p=n-q at c
      change max p (m-p)+j=max q (n-q)+k at a
      have h : m=n := by omega
      have u : j=k := by omega
      subst n q k
      rfl
  simpa only [A,B,card_product,card_range,card_sigma,sq] using inj

lemma box_mass (N G i : ℕ) (hn : 16 ≤ N) (hi : i ≤ N) :
    ((primeBox N G i).card:ℝ)^2*(Real.log N)^2 ≤
      8*(win raw N (2*G) i)^2 + 32*(G:ℝ)^2 := by
  have lo : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have a : ((primeBox N G i).card:ℝ)*Real.log N ≤
      2*∑ p ∈ Ioc (i-2*G) i, vonMangoldt p := by
    calc
      _ = ∑ _p ∈ primeBox N G i, Real.log N := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ primeBox N G i, 2*vonMangoldt p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨_,hp1,hp2⟩ := mem_filter.mp hp
        rw [vonMangoldt_apply_prime hp1]
        have q := Real.log_le_log (by positivity : (0:ℝ) < N) (show (N:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hp2)
        rw [Real.log_pow] at q
        simpa using q
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg))
          (by norm_num)
  have e : win raw N (2*G) i = (∑ p ∈ Ioc (i-2*G) i, vonMangoldt p) -
      ((i-(i-2*G):ℕ):ℝ) := by
    have t : (Icc 1 N).filter (fun p => p ≤ i ∧ i < p+2*G) = Ioc (i-2*G) i := by
      ext p; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
    unfold win
    rw [← sum_filter,t]
    simp [raw,sum_sub_distrib,Nat.card_Ioc]
  have c : ((i-(i-2*G):ℕ):ℝ) ≤ 2*G := by exact_mod_cast (show i-(i-2*G) ≤ 2*G by omega)
  have h : ((primeBox N G i).card:ℝ)*Real.log N ≤ 2*win raw N (2*G) i+4*G := by linarith
  have q := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at q
  linarith [sq_nonneg (2*win raw N (2*G) i-4*G)]

theorem charge (N H G : ℕ) (hn : 16 ≤ N) (hh : 8*H ≤ N) (hg : G ≤ H) (gp : 0 < G)
    (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    (∑ m ∈ range (N+1), ((near N H G m).card:ℝ))*(Real.log N)^2 ≤
      512*C*N*(1+Real.log N)^2 + 160*H*G := by
  have f : (∑ m ∈ range (N+1), ((near N H G m).card:ℝ))*(G:ℝ) ≤
      ∑ i ∈ centers N H, ((primeBox N G i).card:ℝ)^2 := by
    exact_mod_cast count_box N H G hn hh hg
  have cn (i : ℕ) (hi : i ∈ centers N H) : i ≤ N := by
    simp only [centers,mem_Icc] at hi
    omega
  have l : ((centers N H).card:ℝ) ≤ 5*H := by
    have z : (centers N H).card ≤ 5*H := by
      rw [centers,Nat.card_Icc]; omega
    exact_mod_cast z
  have u : (∑ i ∈ centers N H, (win raw N (2*G) i)^2) ≤ energy raw N (2*G) :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (cn i hi))) (fun _ _ _ => sq_nonneg _)
  have t := (J_window N N (by omega) le_rfl C hc (from_integral C s)) (2*G)
  rw [min_eq_left (by omega : 2*G ≤ N)] at t
  push_cast at t
  apply le_of_mul_le_mul_right _ (show 0 < (G:ℝ) by positivity)
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right f (sq_nonneg _)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun i hi => box_mass N G i hn (cn i hi))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ 32*(G:ℝ)^2 by positivity)]

theorem prime_removal (N X J G : ℕ) (hn : 16 ≤ N) (hh : 8*2^J ≤ N)
    (hg : G ≤ 2^J) (gp : 0 < G) (cut : ∀ k < J, 2*2^k ≤ X)
    (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C)
    (budget : (2:ℝ)^J*G ≤ N*(Real.log N)^2) :
    (∑ k ∈ range J,
      |primeHBand N X (2^k) - farHB N X (2^k) (near N (2^J) G)|) ≤
    (96768*C + 3360)*N*(Real.log N)^2 := by
  apply (BlueTotal.adaptive N X J _ cut).trans
  have a := charge N _ _ hn hh hg gp C hc s
  push_cast at a
  have l := log_lower N (by omega)
  have h : 1+Real.log N ≤ 3*Real.log N := by linarith
  have t := pow_le_pow_left₀ (by linarith) h 2
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ C*N by positivity)]

lemma precise (N J G X M k d e i : ℕ) (hd : d < 2*2^k) (he : e < 2*2^k)
    (hk : k < J) (cut : 2*2^k ≤ X) (hm : N ≤ M + 2*2^k) (hi : i ∈ active X M)
    (hp : (i-d).Prime) (hq : (M-i-e).Prime) :
    i ∈ active X M \ strip X M d e (near N (2^J) G) ↔
      i-d + G < M-i-e ∨ M-i-e + G < i-d := by
  have v : 2*2^k ≤ (2:ℕ)^J := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hk
  have a := (mem_filter.mp hi).2
  have q : M-d-e-(i-d)=M-i-e := by omega
  have hf : N ≤ M-d-e+3*2^J := by omega
  have hi1 : i-d ∈ Ioc 0 (M-d-e-1) := mem_Ioc.mpr ⟨by omega,by omega⟩
  have ht : (M-d-e-(i-d)).Prime := q.symm ▸ hq
  rw [mem_sdiff,strip,mem_filter,near,mem_filter]
  simp only [hi,hi1,hf,hp,ht,true_and,and_true]
  rw [q]
  omega

end
end TriangleSharp.BluePrimeGap
#print axioms TriangleSharp.BluePrimeGap.count_box
#print axioms TriangleSharp.BluePrimeGap.box_mass
#print axioms TriangleSharp.BluePrimeGap.charge
#print axioms TriangleSharp.BluePrimeGap.prime_removal
#print axioms TriangleSharp.BluePrimeGap.precise

namespace TriangleSharp.BluePrimeGap
open TriangleSharp.BlueWide
noncomputable section

theorem arithmetic_transfer (C A : ℝ) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (s : SelbergInput C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L J G : ℕ),
      16 ≤ N → admissible N L → J ≤ L → 8*2^J ≤ N → 0 < G → G ≤ 2^J →
      (2:ℝ)^J*G ≤ N*(Real.log N)^2 →
      ((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 ≤ A*(Real.log N)^2 →
      |tri N raw raw - wide N L J (near N (2^J) G)| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,t⟩ := wide_transfer C hc s
  refine ⟨K+63*C*A+96768*C+3360,by positivity,?_⟩
  intro N L J G hn a ho hh gp hg budget scale
  have cut (k : ℕ) (hk : k < J) : 2*2^k ≤ cutoffH L := by
    rw [cutoffH,ite_eq_right (show L ≠ 0 by omega)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have b := t N L J 0 (fun _ => ∅) (by omega) a ho (by simp) (by simp)
  have e : wide N L J (fun _ => ∅) =
      ∑ k ∈ range J, primeHBand N (cutoffH L) (2^k) := by
    apply sum_congr rfl
    intro k h
    have z := farHB_cost N _ _ 0 (fun _ => ∅) (cut k (mem_range.mp h)) (by positivity) (by simp)
    simp only [Nat.cast_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at z
    exact z.symm
  rw [e] at b
  have r := prime_removal N _ J G hn hh hg gp cut C hc s budget
  have d := (abs_sum_le_sum_abs _ _).trans r
  rw [sum_sub_distrib] at d
  unfold wide
  have g := mul_le_mul_of_nonneg_left scale (show 0 ≤ 63*C*N by positivity)
  apply (abs_sub_le _ (∑ k ∈ range J, primeHBand N (cutoffH L) (2^k)) _).trans
  linarith only [b,d,g]

end
end TriangleSharp.BluePrimeGap
#print axioms TriangleSharp.BluePrimeGap.arithmetic_transfer
