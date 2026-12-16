import BlueCrossAll
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueSingle
noncomputable section
set_option maxHeartbeats 500000

lemma local_count (N T n : ℕ) (s : Finset ℕ) (p : ℕ → ℕ)
    (inj : Set.InjOn p s)
    (vs : ∀ i ∈ s, (p i).Prime ∧ N ≤ p i ^ 2 ∧ p i ≤ N ∧ p i ≤ n ∧ n < p i+T) :
    (s.card:ℝ)*Real.log N ≤ 2*(T + win (core 0) N T n) := by
  let w := (Icc 1 N).filter fun a => a ≤ n ∧ n < a+T
  have su : s.image p ⊆ w := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨a,_,b,c⟩ := vs i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a.pos,b⟩,c⟩
  have ct : w.card ≤ T := by
    have b : w ⊆ Ioc (n-T) n := by
      intro a ha
      simp only [w,mem_filter,mem_Icc,mem_Ioc] at *
      omega
    apply (card_le_card b).trans
    rw [Nat.card_Ioc]; omega
  calc
    _ = ∑ i ∈ s, Real.log N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, 2*(1 + core 0 (p i)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b,_⟩ := vs i hi
      by_cases z : N = 0
      · simp [z,core,a,a.pos,vonMangoldt_apply_prime,Real.log_nonneg (show (1:ℝ)≤p i by exact_mod_cast a.one_le)]
      have y := Real.log_le_log (show (0:ℝ)<N by positivity)
        (show (N:ℝ) ≤ (p i : ℝ)^2 by exact_mod_cast b)
      rw [Real.log_pow] at y
      unfold core
      rw [ite_eq_left (show (p i).Prime ∧ 0 < p i from ⟨a,a.pos⟩),vonMangoldt_apply_prime a]
      push_cast at y
      linarith
    _ = 2*∑ i ∈ s.image p, (1 + core 0 i) := by rw [sum_image inj,mul_sum]
    _ ≤ 2*∑ i ∈ w, (1 + core 0 i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg su
      intro i _ _
      unfold core; split <;> linarith [vonMangoldt_nonneg (n:=i)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,win,← sum_filter]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr ct) _) (by norm_num)

lemma charge (C T A G W L : ℝ) (ht : 0 < T)
    (a : 0 ≤ A) (b : A ≤ G) (c : A ≤ T*L) (hc : C ≤ 2*(T+W)) :
    C*A ≤ 4*T*G + L*W^2 := by
  have l : 0 ≤ L := nonneg_of_mul_nonneg_right (a.trans c) ht
  have q : C*T ≤ 4*T*T + W^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hc ht.le,sq_nonneg (T-W),sq_nonneg T]
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_right q a,
    mul_le_mul_of_nonneg_right c (sq_nonneg W), mul_le_mul_of_nonneg_left b (show 0 ≤ 4*T*T by positivity)]


def mass (X M h i : ℕ) := |keepH X h i * keepH X h (M-i)|

lemma endpoint (N M X h T d : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (hd : d ≤ 2*h) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2)
    (s : Finset ℕ) (good : ∀ i ∈ s, i ∈ active X M ∧ (i-d).Prime ∧ N ≤ (i-d)^2 ∧ mass X M h i ≤ T*(h:ℝ)) :
    ∑ i ∈ s, mass X M h i ≤ (33*D+512)*N*h*Real.log N := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have t : (0:ℝ) < T := by positivity
  have th : T ≤ h := le_trans (Nat.le_self_pow (by decide : 2≠0) _) ht2
  let U := range (M-d+1)
  let A := haar (core 0) h
  let G := fun n => A (n+d)^2 + A (M-d-n)^2 + 32*h*(Real.log N)^2
  have gp (n : ℕ) : 0 ≤ G n := by unfold G; positivity
  have eu : U ⊆ range (N+1) := range_mono (by omega)
  have sumA (f : ℕ → ℕ) (inj : Set.InjOn f U) (bd : ∀ n ∈ U, f n ≤ N) :
      ∑ n ∈ U, A (f n)^2 ≤ 4*(D*N*h*(Real.log N)^2) := by
    rw [← sum_image (f:=fun i => A i^2) inj]
    apply le_trans _ ((power_haar _ N h).trans (mul_le_mul_of_nonneg_left (en h) (by norm_num)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro i hi
    obtain ⟨n,q,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (bd n q))
  by_cases ds : M < d
  · have e : s = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have x := mem_filter.mp (good i hi).1
      omega)
    rw [e,sum_empty]; positivity
  have allG : ∑ n ∈ U, G n ≤ (8*D+64)*N*h*(Real.log N)^2 := by
    have b := sumA (fun n => n+d) (by intro i _ j _ e; change i+d=j+d at e; omega) (by intro n q; simp [U] at q; omega)
    have c := sumA (fun n => M-d-n)
      (by intro i hi j hj e; simp [U] at hi hj; change M-d-i=M-d-j at e; omega) (by intro n q; omega)
    have z : (U.card:ℝ) ≤ 2*N := by exact_mod_cast (show U.card ≤ 2*N by simp [U]; omega)
    unfold G
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith only [b,c,mul_le_mul_of_nonneg_right z (show 0 ≤ h*(Real.log N)^2 by positivity)]
  have nearby (i : ℕ) (hi : i ∈ s) (n : ℕ) (q : i-d ≤ n ∧ n < i-d+T) :
      mass X M h i ≤ G n := by
    have y := mem_filter.mp (good i hi).1
    have one (u v : ℕ) (hu : 2*h < u) (hv : u ≤ v) (w : v ≤ N) (z : v-u ≤ T) :
        A u^2 ≤ 2*A v^2 + 32*h*(Real.log N)^2 ∧ A v^2 ≤ 2*A u^2 + 32*h*(Real.log N)^2 := by
      have e := BlueJump.shift_haar N (2*h) h u v le_rfl hu hv w
      simp only [keepH,ite_eq_left hu,ite_eq_left (hu.trans_le hv)] at e
      have a := pow_le_pow_left₀ (abs_nonneg _) e 2
      rw [sq_abs] at a
      have b : ((v-u:ℕ):ℝ)^2 ≤ h := by exact_mod_cast (Nat.pow_le_pow_left z 2).trans ht2
      unfold A
      constructor <;> linarith only [a,mul_le_mul_of_nonneg_right b (sq_nonneg (Real.log N)),
        sq_nonneg (haar (core 0) h u - 2*haar (core 0) h v),
        sq_nonneg (haar (core 0) h v - 2*haar (core 0) h u)]
    have b := (one i (n+d) (by omega) (by omega) (by omega) (by omega)).1
    have c := (one (M-d-n) (M-i) (by omega) (by omega) (by omega) (by omega)).2
    have x := sq_nonneg (|A i| - |A (M-i)|)
    rw [sub_sq,sq_abs,sq_abs] at x
    unfold mass keepH G
    rw [ite_eq_left y.2.1,ite_eq_left y.2.2,abs_mul]
    unfold A at b c x ⊢
    linarith only [x,b,c]
  have avg (i : ℕ) (hi : i ∈ s) :
      (T:ℝ)*mass X M h i ≤ ∑ n ∈ U, if i-d ≤ n ∧ n < i-d+T then min (G n) (T*(h:ℝ)) else 0 := by
    have y := mem_filter.mp (good i hi).1
    have e : (U.filter fun n => i-d ≤ n ∧ n < i-d+T) = Ico (i-d) (i-d+T) := by
      ext; simp [U]; omega
    rw [← sum_filter,e]
    calc
      _ = ∑ _n ∈ Ico (i-d) (i-d+T), mass X M h i := by simp
      _ ≤ _ := sum_le_sum (fun n q => le_min (nearby i hi n (mem_Ico.mp q)) (good i hi).2.2.2)
  have avg2 := sum_le_sum avg
  rw [← mul_sum,sum_comm] at avg2
  have per (n : ℕ) (_hn : n ∈ U) :
      (∑ i ∈ s, if i-d ≤ n ∧ n < i-d+T then min (G n) (T*(h:ℝ)) else 0)*Real.log N ≤
        4*T*G n + h*win (core 0) N T n ^ 2 := by
    let V := s.filter (fun i => i-d ≤ n ∧ n < i-d+T)
    have inj : Set.InjOn (fun i => i-d) V := by
      intro i hi j hj e
      change i-d=j-d at e
      have a := (good i (mem_filter.mp hi).1).2.1.pos
      have b := (good j (mem_filter.mp hj).1).2.1.pos
      omega
    have z := local_count N T n V (fun i => i-d) inj (by
      intro i hi
      obtain ⟨q,r⟩ := mem_filter.mp hi
      obtain ⟨a,b,c,_⟩ := good i q
      have x := mem_range.mp (mem_filter.mp a).1
      exact ⟨b,c,by omega,r⟩)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm]
    exact charge _ _ _ _ _ _ t (le_min (gp n) (by positivity)) (min_le_left _ _) (min_le_right _ _) z
  have e := (mul_le_mul_of_nonneg_right avg2 l.le).trans (by rw [sum_mul]; exact sum_le_sum per :
    _ ≤ ∑ n ∈ U, (4*T*G n + h*win (core 0) N T n ^ 2))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  have r := (sum_le_sum_of_subset_of_nonneg (f:=fun n => win (core 0) N T n ^ 2) eu
    (by intros; positivity)).trans (en T)
  apply le_of_mul_le_mul_left _ (mul_pos t l)
  linarith only [e,mul_le_mul_of_nonneg_left allG (show (0:ℝ) ≤ 4*T by positivity),
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) h),
    show 0 ≤ (N:ℝ)*T*h*(Real.log N)^2 by positivity]


theorem endpoint_full (N M X h T d : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (hh : h ≤ N) (hd : d ≤ 2*h) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2)
    (s : Finset ℕ) (good : ∀ i ∈ s, i ∈ active X M ∧ (i-d).Prime ∧ mass X M h i ≤ T*(h:ℝ)) :
    ∑ i ∈ s, mass X M h i ≤ (33*D+514)*N*h*Real.log N := by
  rw [← sum_filter_add_sum_filter_not s (fun i => N ≤ (i-d)^2)]
  have a := endpoint N M X h T d hn hm cut ht ht2 hd D hD en (s.filter (fun i => N ≤ (i-d)^2)) (by
    intro i hi
    obtain ⟨q,r⟩ := mem_filter.mp hi
    obtain ⟨u,v,w⟩ := good i q
    exact ⟨u,v,r,w⟩)
  let V := s.filter (fun i => ¬ N ≤ (i-d)^2)
  have b : V.card ≤ Nat.sqrt N := by
    have p : V.card ≤ (Icc 1 (Nat.sqrt N)).card := by
      apply card_le_card_of_injOn (fun i => i-d)
      · intro i hi
        obtain ⟨q,r⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨(good i q).2.1.pos,Nat.le_sqrt.mpr (by rw [← pow_two]; exact le_of_not_ge r)⟩
      · intro i hi j hj e
        change i-d=j-d at e
        have x := (good i (mem_filter.mp hi).1).2.1.pos
        have y := (good j (mem_filter.mp hj).1).2.1.pos
        omega
    simpa using p
  have z : (V.card:ℝ)*T ≤ N := by
    exact_mod_cast (Nat.mul_le_mul b (Nat.le_sqrt.mpr (by rw [← pow_two]; exact ht2.trans hh))).trans
      (Nat.sqrt_le N)
  have c : ∑ i ∈ V, mass X M h i ≤ (N:ℝ)*h := by
    apply le_trans (b:=∑ _i ∈ V, T*(h:ℝ))
    · exact sum_le_sum fun i hi => (good i (mem_filter.mp hi).1).2.2
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  unfold V at c
  linarith only [a,c,mul_le_mul_of_nonneg_left (log_lower N hn) (show 0 ≤ (N:ℝ)*h by positivity)]

def strip (X M h T : ℕ) := (BlueJump.event X M h).filter (fun i => mass X M h i ≤ T*(h:ℝ))

lemma strip_bound (N M X h T : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (hh : h ≤ N) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2) :
    ∑ i ∈ strip X M h T, mass X M h i ≤ 6*(33*D+514)*N*h*Real.log N := by
  let S := strip X M h T
  let V := fun d : ℕ => S.filter (fun i => (i-d).Prime)
  have act (i : ℕ) (hi : i ∈ S) := (mem_filter.mp (mem_filter.mp hi).1).1
  have mi (i : ℕ) (hi : i ∈ S) : M-(M-i)=i := by
    have b := mem_range.mp (mem_filter.mp (act i hi)).1
    omega
  have em (i : ℕ) (hi : i ∈ S) : mass X M h (M-i) = mass X M h i := by
    unfold mass; rw [mi i hi,mul_comm]
  have ref (i : ℕ) (hi : i ∈ S) : M-i ∈ S := by
    obtain ⟨b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨BlueJump.reflected _ _ _ _ b,(em i hi).le.trans c⟩
  let f := fun i : ℕ => ((if (i-0).Prime then mass X M h i else 0) +
    (if (i-h).Prime then mass X M h i else 0) + (if (i-2*h).Prime then mass X M h i else 0))
  have per (i : ℕ) (hi : i ∈ S) : mass X M h i ≤ f i + f (M-i) := by
    have q := (mem_filter.mp (mem_filter.mp hi).1).2
    have z : 0 ≤ mass X M h i := abs_nonneg _
    unfold f
    rw [em i hi,Nat.sub_zero,Nat.sub_zero]
    unfold BlueJump.jump at q
    have basic (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
        (if a then mass X M h i else 0) + (if b then mass X M h i else 0) +
          (if c then mass X M h i else 0) ≥ if a ∨ b ∨ c then mass X M h i else 0 := by
      split_ifs <;> first | linarith only [z] | tauto
    apply le_trans _ (add_le_add (basic _ _ _) (basic _ _ _))
    split_ifs <;> first | linarith only [z] | tauto
  have a := sum_le_sum per
  have b : (∑ i ∈ S, f (M-i)) = ∑ i ∈ S, f i := by
    apply sum_bij (fun i _ => M-i) ref
    · intro i hi j hj e; rw [← mi i hi,← mi j hj,e]
    · exact fun i hi => ⟨M-i,ref i hi,mi i hi⟩
    · intros; rfl
  rw [sum_add_distrib,b] at a
  have v (d : ℕ) (hd : d ≤ 2*h) := endpoint_full N M X h T d hn hm cut ht ht2 hh hd D hD en (V d) (by
    intro i hi
    obtain ⟨q,r⟩ := mem_filter.mp hi
    exact ⟨act i q,r,(mem_filter.mp q).2⟩)
  have w : (∑ i ∈ S, f i) ≤ 3*(33*D+514)*N*h*Real.log N := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter]
    change (∑ i ∈ V 0, mass X M h i) + (∑ i ∈ V h, mass X M h i) + (∑ i ∈ V (2*h), mass X M h i) ≤ _
    linarith only [v 0 (by omega),v h (by omega),v (2*h) le_rfl]
  change (∑ i ∈ S, mass X M h i) ≤ _
  linarith only [a,w]

end
end TriangleSharp.BlueSingle
#print axioms TriangleSharp.BlueSingle.strip_bound
