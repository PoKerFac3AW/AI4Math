import BlueComplement
import BlueDoubleJump
open Finset CentralSelberg BlueCenteredPhysical
namespace TriangleSharp.BlueCross
noncomputable section
set_option maxHeartbeats 680000

lemma prime_log (m : ℕ) (hm : 0 < m) (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
    ∑ p ∈ s, Real.log p ≤ Real.log m := by
  have v : (∏ p ∈ s, p) ∣ m := dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd m)
  have pp : 0 < ∏ p ∈ s, p := Nat.pos_of_dvd_of_pos v hm
  have a := Real.log_le_log (show (0:ℝ) < (∏ p ∈ s, p : ℕ) by exact_mod_cast pp)
    (show ((∏ p ∈ s, p : ℕ):ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm v)
  rw [Nat.cast_prod,Real.log_prod] at a
  · exact a
  · exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

lemma mean_small (m y : ℕ) (hm : 0 < m) (hy : 2 ≤ y) (fit : Real.log m ≤ y)
    (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
    (∑ p ∈ s, ((1:ℝ)/p)/(1+1/p)*Real.log p) ≤ 4*Real.log y := by
  have po (p : ℕ) (hp : p ∈ s) : (1:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).one_le
  have a (p : ℕ) (hp : p ∈ s) :
      ((1:ℝ)/p)/(1+1/p)*Real.log p ≤
        (if p ≤ y then Real.log p/p else 0) + Real.log p/y := by
    have h0 : 0 < (p:ℝ) := by linarith [po p hp]
    have l := Real.log_nonneg (po p hp)
    have v := div_le_self (show 0 ≤ (1:ℝ)/p by positivity) (show (1:ℝ) ≤ 1+1/p by simp)
    apply (mul_le_mul_of_nonneg_right v l).trans
    rw [one_div,inv_mul_eq_div]
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h => rw [zero_add]; exact div_le_div_of_nonneg_left l (by positivity) (by exact_mod_cast (le_of_not_ge h))
  apply (sum_le_sum a).trans
  rw [sum_add_distrib,← sum_filter,← sum_div]
  have u : (∑ p ∈ s.filter (fun p => p ≤ y), Real.log p/p) ≤ 2*Real.log y := by
    apply le_trans _ (weighted_harmonic y (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (hs (mem_filter.mp hp).1)⟩
    · intro p hp _
      have l := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      positivity
  have v : (∑ p ∈ s, Real.log p)/y ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact (prime_log m hm s hs).trans fit)
  linarith only [u,v,log_lower y hy]

lemma prod_small (m y : ℕ) (hm : 0 < m) (hy : 2 ≤ y) (fit : Real.log m ≤ y)
    (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
    (∏ p ∈ s, (1+(1:ℝ)/p)) ≤ 2*(1+8*Real.log y) := by
  let d := fun t : Finset ℕ => ∏ p ∈ t, p
  let w := fun t : Finset ℕ => (1:ℝ)/(d t)
  let M := ∏ p ∈ s, (1+(1:ℝ)/p)
  have ly : 0 < Real.log y := by linarith [log_lower y hy]
  have hd (t : Finset ℕ) (ht : t ∈ s.powerset) : 0 < d t :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hs (mem_powerset.mp ht hp))).pos
  have tw (t : Finset ℕ) : w t = ∏ p ∈ t, (1:ℝ)/p := by simp [w,d]
  have tl (t : Finset ℕ) (ht : t ∈ s.powerset) :
      Real.log (d t) = ∑ p ∈ t, Real.log p := by
    unfold d
    rw [Nat.cast_prod,Real.log_prod]
    exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (hs (mem_powerset.mp ht hp))).ne_zero
  have sw : (∑ t ∈ s.powerset, w t) = M := by
    simp_rw [tw]; exact (prod_one_add _).symm
  have mu : (∑ t ∈ s.powerset, w t * Real.log (d t)) ≤ M*(4*Real.log y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mean_small m y hm hy fit s hs) (show 0 ≤ M by unfold M; positivity))
    rw [← powerset_moment s (fun p => (1:ℝ)/p) (fun p => Real.log p) (fun p _ => by positivity)]
    exact le_of_eq (sum_congr rfl fun t ht => by rw [tw,tl t ht])
  have short : (∑ t ∈ s.powerset, if d t ≤ y^8 then w t else 0) ≤ 1+8*Real.log y := by
    let A := s.powerset.filter (fun t => d t ≤ y^8)
    have fac (t : Finset ℕ) (ht : t ∈ A) : (d t).primeFactors = t :=
      Nat.primeFactors_prod (fun p h => Nat.prime_of_mem_primeFactors (hs (mem_powerset.mp (mem_filter.mp ht).1 h)))
    have sub : A.image d ⊆ Icc 1 (y^8) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨hd t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    have h := harmonic_le_one_add_log (y^8)
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_pow,
      Real.log_pow,Nat.cast_ofNat] at h
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity))
    rw [sum_image (fun t ht u hu e => (fac t ht).symm.trans ((congrArg Nat.primeFactors e).trans (fac u hu))),
      ← sum_filter]
    simp only [A,w,one_div,le_refl]
  have pt (t : Finset ℕ) (ht : t ∈ s.powerset) :
      w t * (8*Real.log y) ≤ (if d t ≤ y^8 then w t else 0) * (8*Real.log y) + w t*Real.log (d t) := by
    have wp : 0 ≤ w t := by unfold w; positivity
    split
    · exact le_add_of_nonneg_right (mul_nonneg wp (Real.log_nonneg (by exact_mod_cast hd t ht)))
    next no =>
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ wp
      have u := Real.log_le_log (show (0:ℝ)<((y^8:ℕ):ℝ) by positivity)
        (show ((y^8:ℕ):ℝ) ≤ d t by exact_mod_cast le_of_not_ge no)
      simpa [Real.log_pow] using u
  have h := sum_le_sum pt
  rw [sum_add_distrib,← sum_mul,← sum_mul,sw] at h
  apply le_of_mul_le_mul_right _ ly
  change M*Real.log y ≤ _
  linarith only [mu,h,mul_le_mul_of_nonneg_right short ly.le]

lemma singular_bound (m y : ℕ) (hm : 2 ≤ m) (hy : 2 ≤ y) (fit : Real.log m ≤ y) :
    singular m ≤ 6*(1+8*Real.log y) := by
  let s := m.primeFactors.filter fun p => 2 < p
  have sub : s ⊆ Ioc 2 m := fun p h => mem_Ioc.mpr
    ⟨(mem_filter.mp h).2,Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)⟩
  have f : (∏ p ∈ s, BlueShort.fac p) ≤ 3 := by
    apply le_trans (b:=∏ p ∈ Ioc 2 m, BlueShort.fac p)
    · exact prod_le_prod_of_subset_of_one_le₀ sub
        (fun p h => zero_le_one.trans (BlueShort.fac_ge p (mem_Ioc.mp (sub h)).1))
        (fun p h _ => BlueShort.fac_ge p (mem_Ioc.mp h).1)
    rw [BlueShort.telescope m hm,div_le_iff₀ (by positivity)]
    linarith
  have e : singular m = (∏ p ∈ s, BlueShort.fac p) * ∏ p ∈ s, (1+(1:ℝ)/p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    have a : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    have b : 0 < (p:ℝ)-2 := by linarith
    unfold BlueShort.fac
    field_simp
    ring
  rw [e]
  exact (mul_le_mul f (prod_small m y (by omega) hy fit s (filter_subset _ _)) (by positivity) (by norm_num)).trans_eq (by ring)

#print axioms singular_bound

def BT (B : ℝ) (N k : ℕ) := ∀ a d : ℕ, 2 ≤ d → d ≤ N → 2 ∣ d → a+2^(k/2) ≤ d+1 →
    (((Ico a (a+2^(k/2))).filter (fun m : ℕ => m.Prime ∧ (d-m).Prime)).card:ℝ) * ((k:ℝ)+1)^2 ≤
      B*2^(k/2)

theorem all_BT : ∃ B : ℝ, 0 < B ∧ ∀ N r : ℕ, 0 < r → Real.log N ≤ (2:ℝ)^r →
    ∀ k, BT (B*(r+1)) N k := by
  obtain ⟨L,l,t⟩ := KcDev.IntervalSieve.complement_pairs
  let B : ℝ := (2*(L:ℝ)+1)^2 + 4114*64*48
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B,bp,?_⟩
  intro N r hr hl k a d hd dn dv ad

  let T : ℕ := 2^(k/2)
  by_cases e : k/2 < L
  · have c : (((Ico a (a+T)).filter (fun m : ℕ => m.Prime ∧ (d-m).Prime)).card:ℝ) ≤ T := by
      exact_mod_cast (card_le_card (filter_subset (fun m : ℕ => m.Prime ∧ (d-m).Prime) (Ico a (a+T)))).trans_eq
        (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
    have h : (k:ℝ) ≤ 2*L := by exact_mod_cast (show k ≤ 2*L by omega)
    have q : ((k:ℝ)+1)^2 ≤ B := by
      apply (pow_le_pow_left₀ (by positivity) (add_le_add h le_rfl) 2).trans
      unfold B; linarith
    have v : ((k:ℝ)+1)^2 ≤ B*(r+1) := q.trans (le_mul_of_one_le_right bp.le (by simp))
    have u := mul_le_mul c v (sq_nonneg _) (Nat.cast_nonneg _)
    rw [mul_comm (T:ℝ)] at u
    simpa [T] using u
  have eh : L ≤ T := (le_of_not_gt e).trans (Nat.lt_two_pow_self).le

  have hk : 1 ≤ k := by omega
  have fit : Real.log d ≤ (2^r:ℕ) := by
    push_cast
    exact (Real.log_le_log (by positivity) (by exact_mod_cast dn)).trans hl
  have z := t a T d eh (by omega) dv ad
  have b := singular_bound d (2^r) hd (by
    have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ r from hr)
    simpa using this) fit
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at b
  have ss : singular d ≤ 48*(r+1) := by
    linarith only [b,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r),
      Nat.cast_nonneg (α:=ℝ) r]
  have lp : 0 < Real.log T := by linarith [log_lower T (by omega)]
  have u : ((k:ℝ)+1)^2 ≤ (8*Real.log T)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have r : (k:ℝ)+1 ≤ 4*((k/2:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ 4*(k/2) by omega)
    unfold T
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [r,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (k/2)),
      Nat.cast_nonneg (α:=ℝ) (k/2)]

  have ze : (((Ico a (a+T)).filter (fun m : ℕ => m.Prime ∧ (d-m).Prime)).card:ℝ) * (Real.log T)^2 ≤
      4114*(T:ℝ)*singular d := (le_div_iff₀ (by positivity)).mp z
  change (((Ico a (a+T)).filter (fun m : ℕ => m.Prime ∧ (d-m).Prime)).card:ℝ) * ((k:ℝ)+1)^2 ≤ _
  rw [show (2:ℝ)^(k/2) = T by simp [T]]
  unfold B
  linarith only [ze,mul_le_mul_of_nonneg_left u
    (Nat.cast_nonneg (α:=ℝ) ((Ico a (a+T)).filter (fun m : ℕ => m.Prime ∧ (d-m).Prime)).card),
    mul_nonneg (sq_nonneg (2*(L:ℝ)+1)) (show 0 ≤ ((r:ℝ)+1)*T by positivity),
    mul_le_mul_of_nonneg_left ss (Nat.cast_nonneg (α:=ℝ) T)]

def left (h i : ℕ) : Prop := i.Prime ∨ (i-h).Prime ∨ (i-2*h).Prime
instance (h i : ℕ) : Decidable (left h i) := by unfold left; infer_instance
def event (X M h : ℕ) := (active X M).filter (fun i => left h i ∧ left h (M-i))

lemma reflected (X M h i : ℕ) (hi : i ∈ event X M h) : M-i ∈ event X M h := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨r,u,v⟩ := mem_filter.mp a
  have t := mem_range.mp r
  rw [event,mem_filter,active,mem_filter,mem_range,show M-(M-i)=i by omega]
  exact ⟨⟨by omega,v,u⟩,And.symm b⟩

lemma count_local (N M X k j : ℕ) (B : ℝ) (hb : 0 < B) (bt : BT B N k)
    (hm : M ≤ N) (cut : 4*2^k ≤ X) :
    (((event X M (2^k)).filter (fun i => i ≤ j ∧ j < i+2^(k/2))).card:ℝ) *
      ((k:ℝ)+1)^2 ≤ 9*B*2^(k/2) := by
  let T : ℕ := 2^(k/2)
  let h : ℕ := 2^k
  have ht : 0 < T := by unfold T; positivity
  have th : T ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
  change 4*h ≤ X at cut
  let s := (event X M h).filter (fun i => i ≤ j ∧ j < i+T)
  let U := range 3 ×ˢ range 3
  let u := fun (b : ℕ × ℕ) => s.filter (fun i => (i-b.1*h).Prime ∧ (M-i-b.2*h).Prime)
  have rep (i : ℕ) (p : left h i) : ∃ b ∈ range 3, (i-b*h).Prime := by
    rcases p with p|p|p
    · exact ⟨0,by decide,by simpa using p⟩
    · exact ⟨1,by decide,by simpa using p⟩
    · exact ⟨2,by decide,p⟩
  have cover : s ⊆ U.biUnion u := by
    intro i hi
    obtain ⟨p,q⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
    obtain ⟨b,hb,v⟩ := rep _ p
    obtain ⟨c,hc,w⟩ := rep _ q
    exact mem_biUnion.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,mem_filter.mpr ⟨hi,v,w⟩⟩
  have one (b : ℕ × ℕ) (hbu : b ∈ U) :
      ((u b).card:ℝ) * ((k:ℝ)+1)^2 ≤ B*2^(k/2) := by
    obtain ⟨hb1,hb2⟩ := mem_product.mp hbu
    let x := b.1*h
    let y := b.2*h
    let d := M-x-y
    let a := j+1-T-x
    have b1 : x ≤ 2*h := Nat.mul_le_mul_right h (Nat.le_of_lt_succ (mem_range.mp hb1))
    have b2 : y ≤ 2*h := Nat.mul_le_mul_right h (Nat.le_of_lt_succ (mem_range.mp hb2))
    by_cases emp : (u b).Nonempty
    · obtain ⟨l,hl⟩ := emp
      obtain ⟨sl,p,q⟩ := mem_filter.mp hl
      obtain ⟨e,v,z⟩ := mem_filter.mp sl
      have g := (mem_filter.mp (mem_filter.mp e).1).2
      change (l-x).Prime at p
      change (M-l-y).Prime at q
      have hi : a+T ≤ d+1 := by unfold a d; omega
      have dl : 2 ≤ d := by unfold d; omega
      have dn : d ≤ N := by unfold d; omega
      have dv : 2 ∣ d := by
        have r := (p.odd_of_ne_two (by omega)).add_odd (q.odd_of_ne_two (by omega))
        rw [show l-x+(M-l-y)=d by unfold d; omega] at r
        exact even_iff_two_dvd.mp r
      have onec : (u b).card ≤ ((Ico a (a+T)).filter (fun m => m.Prime ∧ (d-m).Prime)).card := by
        apply card_le_card_of_injOn (fun i => i-x)
        · intro i ii
          obtain ⟨si,pp,qq⟩ := mem_filter.mp ii
          obtain ⟨ei,vi,zi⟩ := mem_filter.mp si
          have gi := (mem_filter.mp (mem_filter.mp ei).1).2
          rw [mem_coe,mem_filter,mem_Ico,show d-(i-x)=M-i-y by unfold d; omega]
          exact ⟨by change a ≤ i-x ∧ i-x < a+T; unfold a; omega,pp,qq⟩
        · intro i ii l ll eq
          have gi := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ii).1).1).1).2
          have gl := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ll).1).1).1).2
          change i-x=l-x at eq
          omega
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr onec) (sq_nonneg _)).trans
        (bt _ _ dl dn dv hi)
    · rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero,zero_mul]; positivity
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le))
    (sq_nonneg _)).trans
  rw [Nat.cast_sum,sum_mul]
  apply (sum_le_sum one).trans
  rw [sum_const,nsmul_eq_mul,show U.card = 9 by simp [U]]
  exact le_of_eq (by push_cast; ring)

open BlueJump (shift_haar)

lemma jump_energy (N M X h T k : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (B : ℝ) (hb : 0 < B) (bt : BT B N k)
    (heq : h = 2^k) (teq : T = 2^(k/2))
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, keepH X h i ^ 2) * ((k:ℝ)+1)^2 ≤
      9*B*(8*D+64)*N*h*(Real.log N)^2 := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have t : 0 < ((k:ℝ)+1)^2 := by positivity
  let g := fun j => 2*keepH X h j ^2 + 32*h*(Real.log N)^2
  have gn (j : ℕ) : 0 ≤ g j := by unfold g; positivity
  have allE : (∑ j ∈ range (N+1), g j) ≤ (8*D+64)*N*h*(Real.log N)^2 := by
    have b : power2 (keepH X h) N ≤ 4*(D*N*h*(Real.log N)^2) := by
      apply le_trans _ ((power_haar _ _ _).trans (mul_le_mul_of_nonneg_left en (by norm_num)))
      refine sum_le_sum fun i _ => ?_
      unfold keepH; split
      · exact le_rfl
      · simp [sq_nonneg]
    unfold g
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    unfold power2 at b
    have z : ((N+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
    linarith only [b,mul_le_mul_of_nonneg_right z (show 0 ≤ h*(Real.log N)^2 by positivity)]
  have localE (i : ℕ) (hi : i ∈ event X M h) :
      T * keepH X h i ^2 ≤ ∑ j ∈ range (N+1), if i ≤ j ∧ j < i+T then g j else 0 := by
    obtain ⟨r,b,c⟩ := mem_filter.mp (mem_filter.mp hi).1
    have th : T ≤ h := le_trans (Nat.le_self_pow (by decide : 2≠0) _) ht2
    have e : ((range (N+1)).filter fun j => i ≤ j ∧ j < i+T) = Ico i (i+T) := by
      ext j; simp; omega
    rw [← sum_filter,e]
    calc
      _ = ∑ _j ∈ Ico i (i+T), keepH X h i ^2 := by rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨p,q⟩ := mem_Ico.mp hj
        have v := shift_haar N X h i j (by omega) b p (by omega)
        have u : ((j-i:ℕ):ℝ)^2 ≤ h := by
          exact_mod_cast (Nat.pow_le_pow_left (show j-i ≤ T by omega) 2).trans ht2
        have f := pow_le_pow_left₀ (abs_nonneg _) v 2
        rw [sq_abs] at f
        unfold g
        linarith only [f,mul_le_mul_of_nonneg_right u (sq_nonneg (Real.log N)),
          sq_nonneg (keepH X h i - 2*keepH X h j)]
  have a := sum_le_sum localE
  rw [← mul_sum,sum_comm] at a
  have b : T * (∑ i ∈ event X M h, keepH X h i ^2) ≤
      9*B*T/((k:ℝ)+1)^2*((8*D+64)*N*h*(Real.log N)^2) := by
    apply a.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left allE (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ t).mpr (by
      rw [heq,teq,Nat.cast_pow,Nat.cast_ofNat]
      exact count_local N M X k j B hb bt hm (by rw [← heq]; exact cut))) (gn j)
  field_simp at b
  linarith only [b]

lemma jump_mass (N M X h T k : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 4*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (B : ℝ) (hb : 0 < B) (bt : BT B N k)
    (heq : h = 2^k) (teq : T = 2^(k/2))
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, |keepH X h i * keepH X h (M-i)|) * ((k:ℝ)+1)^2 ≤
      9*B*(8*D+64)*N*h*(Real.log N)^2 := by
  have t : 0 < ((k:ℝ)+1)^2 := by positivity
  apply le_trans _ (jump_energy N M X h T k hn hm cut ht ht2 B hb bt heq teq D hd en)
  apply mul_le_mul_of_nonneg_right _ t.le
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

def stripMass (X M h : ℕ) := ∑ i ∈ event X M h, |keepH X h i * keepH X h (M-i)|
def jumpsHB (N X h : ℕ) :=
  (11*stripMass X N h + 8*stripMass X (N-h) h + 2*stripMass X (N-2*h) h)/(12*h)


theorem RH_cross_layer (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X k r : ℕ), 2 ≤ N → 0 < r → Real.log N ≤ (2:ℝ)^r → 4*2^k ≤ X →
      jumpsHB N X (2^k) * ((k:ℝ)+1)^2 ≤ K*(r+1)*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,en⟩ := BlueCount.core_energy C hc.le s
  obtain ⟨B,hb,bt⟩ := all_BT
  refine ⟨18*B*(8*D+64),by positivity,?_⟩
  intro N X k r hn hr fit cut
  have ht : (2^(k/2):ℕ)^2 ≤ 2^k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v (M : ℕ) (hm : M ≤ N) :
      stripMass X M (2^k) * ((k:ℝ)+1)^2 ≤
        9*(B*(r+1))*(8*D+64)*N*((2^k:ℕ):ℝ)*(Real.log N)^2 :=
    jump_mass N M X _ _ k hn hm cut (by positivity) ht _ (by positivity)
      (bt N r hr fit k) rfl rfl D hd (en N hn _)
  unfold jumpsHB
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [v N le_rfl,v (N-2^k) (by omega),v (N-2*2^k) (by omega),
    show 0 ≤ B*(r+1)*(8*D+64)*N*((2^k:ℕ):ℝ)*(Real.log N)^2 by positivity]

theorem RH_cross_tail (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X J r : ℕ), 2 ≤ N → 0 < r → Real.log N ≤ (2:ℝ)^r →
      r ≤ J → 2*2^J ≤ X →
      (∑ k ∈ Ico r J, jumpsHB N X (2^k)) ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,t⟩ := RH_cross_layer rh
  refine ⟨2*K,by positivity,?_⟩
  intro N X J r hn hr fit hJ hx
  let f (i : ℕ) := (2:ℝ)/((i:ℝ)+1)
  have nn : 0 ≤ K*(r+1)*N*(Real.log N)^2 := by positivity
  calc
    _ ≤ ∑ k ∈ Ico r J, K*(r+1)*N*(Real.log N)^2 * (f k - f (k+1)) := by
      refine sum_le_sum fun k he => ?_
      have cut : 4*2^k ≤ X := by
        have a : 2*2^k ≤ 2^J := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp he).2
        omega
      apply ((le_div_iff₀ (by positivity)).mpr (t N X k r hn hr fit cut)).trans
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ nn
      unfold f
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
    _ ≤ _ := by
      have z := sum_range_sub' f J
      rw [← sum_range_add_sum_Ico _ hJ,sum_range_sub'] at z
      rw [← mul_sum,show (∑ k ∈ Ico r J, (f k - f (k+1))) = f r - f J by linarith only [z]]
      apply (mul_le_mul_of_nonneg_left (sub_le_self _ (show 0 ≤ f J by unfold f; positivity)) nn).trans_eq
      unfold f
      field_simp

end
end TriangleSharp.BlueCross
#print axioms TriangleSharp.BlueCross.all_BT
#print axioms TriangleSharp.BlueCross.count_local
#print axioms TriangleSharp.BlueCross.RH_cross_layer
#print axioms TriangleSharp.BlueCross.RH_cross_tail
