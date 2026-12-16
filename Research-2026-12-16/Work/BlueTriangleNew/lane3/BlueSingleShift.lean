import BlueSingleAll
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueSingle
noncomputable section
set_option maxHeartbeats 620000

lemma haar_increment (f : ℕ → ℝ) (h i u : ℕ) (hi : 2*h ≤ i) :
    haar f h (i+u) - haar f h i =
    boxW f u (i+u) - 2*boxW f u (i+u-h) + boxW f u (i+u-2*h) := by
  let P := fun n => ∑ a ∈ Ioc 0 n, f a
  have e (n t : ℕ) : boxW f t n = P n - P (n-t) := by
    unfold boxW win P
    rw [← sum_filter,show ((Icc 1 n).filter (fun a => a ≤ n ∧ n < a+t)) = Ioc (n-t) n by
      ext; simp; omega]
    rw [eq_sub_iff_add_eq',sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sub_le _ _)]
  simp only [haar,e]
  rw [show i+u-h-h=i+u-2*h by omega,show i-h-h=i-2*h by omega,show i+u-u=i by omega,
    show i+u-h-u=i-h by omega,show i+u-2*h-u=i-2*h by omega]
  ring

lemma shift_cost (f : ℕ → ℝ) (N h u : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (inj : Set.InjOn a s)
    (bd : ∀ i ∈ s, 2*h ≤ a i ∧ a i + u ≤ N) :
    ∑ i ∈ s, (haar f h (a i+u)-haar f h (a i))^2 ≤ 18*energy f N u := by
  have one (b : ℕ) (hb : b ≤ 2*h) :
      ∑ i ∈ s, boxW f u (a i+u-b)^2 ≤ energy f N u := by
    have q : Set.InjOn (fun i => a i+u-b) s := by
      intro i hi j hj e
      change a i+u-b=a j+u-b at e
      have p := bd i hi
      have r := bd j hj
      exact inj hi hj (by omega)
    rw [← sum_image (f:=fun n => boxW f u n ^ 2) q]
    apply le_trans (b:=∑ n ∈ range (N+1), boxW f u n ^ 2)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (bd i hi).2))
    · apply le_of_eq
      refine sum_congr rfl fun n hn => ?_
      rw [box_eq f N u n (Nat.le_of_lt_succ (mem_range.mp hn))]
  calc
    _ ≤ ∑ i ∈ s, 6*(boxW f u (a i+u)^2 + boxW f u (a i+u-h)^2 + boxW f u (a i+u-2*h)^2) := by
      refine sum_le_sum fun i hi => ?_
      rw [haar_increment f h _ u (bd i hi).1]
      generalize boxW f u (a i+u) = x
      generalize boxW f u (a i+u-h) = y
      generalize boxW f u (a i+u-2*h) = z
      linarith only [sq_nonneg (2*x+y),sq_nonneg (2*z+y),sq_nonneg (x-z)]
    _ ≤ _ := by
      have q := one 0 (by omega)
      simp only [Nat.sub_zero] at q
      rw [← mul_sum,sum_add_distrib,sum_add_distrib]
      linarith only [q,one h (by omega),one (2*h) le_rfl]


lemma long_endpoint (N M X h T d : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (th : T ≤ h) (ht2 : ∀ u : ℕ, u < T → (u:ℝ)*Real.log N ≤ h) (hd : d ≤ 2*h) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2)
    (s : Finset ℕ) (good : ∀ i ∈ s, i ∈ active X M ∧ (i-d).Prime ∧ N ≤ (i-d)^2 ∧ mass X M h i ≤ T*(h:ℝ)) :
    ∑ i ∈ s, mass X M h i ≤ (69*D+512)*N*h*Real.log N := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have t : (0:ℝ) < T := by positivity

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
  let E := fun i u => (A (i+u) - A i)^2 + (A (M-i) - A (M-i-u))^2
  have err (u : ℕ) (hu : u ∈ range T) :
      ∑ i ∈ s, E i u ≤ 36*D*N*h*Real.log N := by
    have ut := mem_range.mp hu
    have le (i : ℕ) (hi : i ∈ s) := mem_filter.mp (good i hi).1
    have x := shift_cost (core 0) N h u s id (by intro i _ j _ e; exact e)
      (by intro i hi; have := le i hi; simp only [id]; omega)
    have y := shift_cost (core 0) N h u s (fun i => M-i-u)
      (by intro i hi j hj e
          change M-i-u=M-j-u at e
          have r := le i hi
          have v := le j hj
          omega)
      (by intro i hi; have := le i hi; omega)
    have z : ∑ i ∈ s, (A (M-i)-A (M-i-u))^2 ≤ 18*energy (core 0) N u := by
      apply le_trans _ y
      refine sum_le_sum fun i hi => ?_
      have := le i hi
      rw [show M-i-u+u=M-i by omega]
    unfold E
    rw [sum_add_distrib]
    simp only [id] at x
    have b := mul_le_mul_of_nonneg_left (ht2 u ut) (show 0 ≤ D*N*Real.log N by positivity)
    unfold A at z ⊢
    linarith only [x,z,en u,b]
  have eall : ∑ i ∈ s, ∑ u ∈ range T, E i u ≤ T*(36*D*N*h*Real.log N) := by
    rw [sum_comm]
    apply (sum_le_sum err).trans
    rw [sum_const,card_range,nsmul_eq_mul]
  have avg (i : ℕ) (hi : i ∈ s) :
      (T:ℝ)*mass X M h i ≤ (∑ n ∈ U, if i-d ≤ n ∧ n < i-d+T then min (G n) (T*(h:ℝ)) else 0) +
        ∑ u ∈ range T, E i u := by
    have y := mem_filter.mp (good i hi).1
    have e : (U.filter fun n => i-d ≤ n ∧ n < i-d+T) = Ico (i-d) (i-d+T) := by
      ext; simp [U]; omega
    have img : (range T).image (fun u => i-d+u) = Ico (i-d) (i-d+T) := by
      ext n; simp only [mem_image,mem_range,mem_Ico]
      constructor
      · rintro ⟨u,q,rfl⟩; omega
      · intro q; exact ⟨n-(i-d),by omega,by omega⟩
    rw [← sum_filter,e,← img,sum_image (by
      intro u _ v _ q; change i-d+u=i-d+v at q; omega),← sum_add_distrib]
    calc
      _ = ∑ _u ∈ range T, mass X M h i := by simp
      _ ≤ _ := by
        refine sum_le_sum fun u hu => ?_
        rw [← min_add_add_right]
        refine le_min ?_ ((good i hi).2.2.2.trans (le_add_of_nonneg_right (by unfold E; positivity)))
        have v := mem_range.mp hu
        have b := sq_nonneg (|A i| - |A (M-i)|)
        rw [sub_sq,sq_abs,sq_abs] at b
        unfold mass keepH
        rw [ite_eq_left y.2.1,ite_eq_left y.2.2,abs_mul]
        unfold G E
        rw [show i-d+u+d=i+u by omega, show M-d-(i-d+u)=M-i-u by omega]
        change |A i| * |A (M-i)| ≤ _
        linarith only [b,sq_nonneg (A i - 2*A (i+u)),sq_nonneg (A (M-i) - 2*A (M-i-u)),
          show 0 ≤ (h:ℝ)*(Real.log N)^2 by positivity]
  have avg2 := sum_le_sum avg
  rw [← mul_sum,sum_add_distrib,sum_comm] at avg2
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
  have e := sum_le_sum per
  rw [← sum_mul] at e
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  have r := (sum_le_sum_of_subset_of_nonneg (f:=fun n => win (core 0) N T n ^ 2) eu
    (by intros; positivity)).trans (en T)
  apply le_of_mul_le_mul_left _ (mul_pos t l)
  linarith only [mul_le_mul_of_nonneg_right avg2 l.le,mul_le_mul_of_nonneg_right eall l.le,e,mul_le_mul_of_nonneg_left allG (show (0:ℝ) ≤ 4*T by positivity),
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) h),
    show 0 ≤ (N:ℝ)*T*h*(Real.log N)^2 by positivity]


theorem long_endpoint_full (N M X h T d : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (th : T ≤ h) (ht2 : ∀ u : ℕ, u < T → (u:ℝ)*Real.log N ≤ h) (hh : h ≤ N) (hd : d ≤ 2*h) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2)
    (s : Finset ℕ) (good : ∀ i ∈ s, i ∈ active X M ∧ (i-d).Prime ∧ mass X M h i ≤ T*(h:ℝ)) :
    ∑ i ∈ s, mass X M h i ≤ (69*D+514)*N*h*Real.log N := by
  rw [← sum_filter_add_sum_filter_not s (fun i => N ≤ (i-d)^2)]
  have a := long_endpoint N M X h T d hn hm cut ht th ht2 hd D hD en (s.filter (fun i => N ≤ (i-d)^2)) (by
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
    by_cases v : V.Nonempty
    · obtain ⟨i,hi⟩ := v
      obtain ⟨w,q⟩ := mem_filter.mp hi
      have y := mem_filter.mp (good i w).1
      have r : T^2 ≤ N := (Nat.pow_le_pow_left (show T ≤ i-d by omega) 2).trans (le_of_not_ge q)
      exact_mod_cast (Nat.mul_le_mul b (Nat.le_sqrt.mpr (by rw [← pow_two]; exact r))).trans
        (Nat.sqrt_le N)
    · simp [not_nonempty_iff_eq_empty.mp v]
  have c : ∑ i ∈ V, mass X M h i ≤ (N:ℝ)*h := by
    apply le_trans (b:=∑ _i ∈ V, T*(h:ℝ))
    · exact sum_le_sum fun i hi => (good i (mem_filter.mp hi).1).2.2
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  unfold V at c
  linarith only [a,c,mul_le_mul_of_nonneg_left (log_lower N hn) (show 0 ≤ (N:ℝ)*h by positivity)]
lemma long_strip_bound (N M X h T : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (th : T ≤ h) (ht2 : ∀ u : ℕ, u < T → (u:ℝ)*Real.log N ≤ h) (hh : h ≤ N) (D : ℝ) (hD : 0 ≤ D)
    (en : ∀ t, energy (core 0) N t ≤ D*N*t*(Real.log N)^2) :
    ∑ i ∈ strip X M h T, mass X M h i ≤ 6*(69*D+514)*N*h*Real.log N := by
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
  have v (d : ℕ) (hd : d ≤ 2*h) := long_endpoint_full N M X h T d hn hm cut ht th ht2 hh hd D hD en (V d) (by
    intro i hi
    obtain ⟨q,r⟩ := mem_filter.mp hi
    exact ⟨act i q,r,(mem_filter.mp q).2⟩)
  have w : (∑ i ∈ S, f i) ≤ 3*(69*D+514)*N*h*Real.log N := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter]
    change (∑ i ∈ V 0, mass X M h i) + (∑ i ∈ V h, mass X M h i) + (∑ i ∈ V (2*h), mass X M h i) ≤ _
    linarith only [v 0 (by omega),v h (by omega),v (2*h) le_rfl]
  change (∑ i ∈ S, mass X M h i) ≤ _
  linarith only [a,w]
def depth (N h : ℕ) := ⌈(h:ℝ)/(1+Real.log N)⌉₊

lemma depth_spec (N h : ℕ) (hn : 2 ≤ N) (hp : 0 < h) :
    0 < depth N h ∧ depth N h ≤ h ∧ (∀ u : ℕ, u < depth N h → (u:ℝ)*Real.log N ≤ h) ∧
      (h:ℝ)^2/(1+Real.log N) ≤ depth N h * (h:ℝ) := by
  have hl : 0 ≤ Real.log N := by linarith [log_lower N hn]
  have hv : 0 < 1 + Real.log N := by positivity
  unfold depth
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,?_,?_⟩
  · exact div_le_self (by positivity) (by linarith)
  · intro u hu
    have b := (lt_div_iff₀ hv).mp (Nat.lt_ceil.mp hu)
    linarith only [b,Nat.cast_nonneg (α:=ℝ) u]
  · rw [pow_two,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)


end
end TriangleSharp.BlueSingle
#print axioms TriangleSharp.BlueSingle.long_strip_bound
