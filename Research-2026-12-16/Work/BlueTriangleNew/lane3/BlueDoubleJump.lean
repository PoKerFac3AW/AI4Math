import BlueHaarJump
import BlueBrunTwo
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueDouble
noncomputable section
set_option maxHeartbeats 650000
open BlueJump (shift_haar)

def pairP (b d : ℕ) := b.Prime ∧ (b+d).Prime
instance (b d : ℕ) : Decidable (pairP b d) := by unfold pairP; infer_instance
def two (h i : ℕ) := pairP (i-h) h ∨ pairP (i-2*h) h ∨ pairP (i-2*h) (2*h)
instance (h i : ℕ) : Decidable (two h i) := by unfold two; infer_instance
def event (X M h : ℕ) := (active X M).filter (fun i => two h i ∨ two h (M-i))

lemma reflected (X M h i : ℕ) (hi : i ∈ event X M h) : M-i ∈ event X M h := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨r,u,v⟩ := mem_filter.mp a
  have t := mem_range.mp r
  rw [event,mem_filter,active,mem_filter,mem_range,show M-(M-i)=i by omega]
  exact ⟨⟨by omega,v,u⟩,Or.symm b⟩

lemma singular_pow (k : ℕ) : CentralSelberg.singular (2^k) = 1 := by
  have z : (Nat.primeFactors (2^k)).filter (fun p => 2 < p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h,b⟩ := mem_filter.mp hp
    have v := (Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h)
    exact (not_le.mpr b) (Nat.le_of_dvd (by norm_num) v)
  unfold CentralSelberg.singular
  rw [z,prod_empty]

def BT (B : ℝ) (k : ℕ) := ∀ a d : ℕ, d=2^k ∨ d=2*2^k →
    (((Ico a (a+2^(k/2))).filter (fun m => pairP m d)).card:ℝ) * ((k:ℝ)+1)^2 ≤
      B*2^(k/2)

theorem all_BT : ∃ B : ℝ, 0 < B ∧ ∀ k, BT B k := by
  obtain ⟨L,l,t⟩ := KcDev.IntervalSieve.shifted_prime_pairs_2d
  let B : ℝ := (2*(L:ℝ)+1)^2 + 4114*64
  refine ⟨B,by unfold B; positivity,?_⟩
  intro k a d hd
  let T : ℕ := 2^(k/2)
  by_cases e : k/2 < L
  · have c : (((Ico a (a+T)).filter (fun m => pairP m d)).card:ℝ) ≤ T := by
      exact_mod_cast (card_le_card (filter_subset (fun m => pairP m d) (Ico a (a+T)))).trans_eq
        (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
    have h : (k:ℝ) ≤ 2*L := by exact_mod_cast (show k ≤ 2*L by omega)
    have q : ((k:ℝ)+1)^2 ≤ B := by
      apply (pow_le_pow_left₀ (by positivity) (add_le_add h le_rfl) 2).trans
      unfold B; linarith
    have u := mul_le_mul c q (sq_nonneg _) (Nat.cast_nonneg _)
    rw [mul_comm (T:ℝ)] at u
    simpa [T] using u
  have eh : L ≤ T := (le_of_not_gt e).trans (Nat.lt_two_pow_self).le
  have hk : 1 ≤ k := by omega
  have dp : 0 < d := by rcases hd with h|h <;> rw [h] <;> positivity
  have dv : 2 ∣ d := by
    rcases hd with h|h
    · rw [h]; exact dvd_pow_self _ (by omega)
    · rw [h]; exact dvd_mul_right _ _
  have sv : CentralSelberg.singular d = 1 := by
    rcases hd with h|h
    · rw [h,singular_pow]
    · rw [h,← pow_succ',singular_pow]
  have z := t a T d eh dp dv
  rw [sv,mul_one] at z
  have lp : 0 < Real.log T := by linarith [log_lower T (by omega)]
  have u : ((k:ℝ)+1)^2 ≤ (8*Real.log T)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have r : (k:ℝ)+1 ≤ 4*((k/2:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ 4*(k/2) by omega)
    unfold T
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [r,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (k/2)),
      Nat.cast_nonneg (α:=ℝ) (k/2)]
  have ze : (((Ico a (a+T)).filter (fun m => pairP m d)).card:ℝ) * (Real.log T)^2 ≤
      4114*(T:ℝ) := (le_div_iff₀ (by positivity)).mp z
  change (((Ico a (a+T)).filter (fun m => pairP m d)).card:ℝ) * ((k:ℝ)+1)^2 ≤ _
  rw [show (2:ℝ)^(k/2) = T by simp [T]]
  unfold B
  linarith only [ze,mul_le_mul_of_nonneg_left u
    (Nat.cast_nonneg (α:=ℝ) ((Ico a (a+T)).filter (fun m => pairP m d)).card),
    mul_nonneg (sq_nonneg (2*(L:ℝ)+1)) (Nat.cast_nonneg (α:=ℝ) T)]

lemma count_local (M X k j : ℕ) (B : ℝ) (bt : BT B k) :
    (((event X M (2^k)).filter (fun i => i ≤ j ∧ j < i+2^(k/2))).card:ℝ) *
      ((k:ℝ)+1)^2 ≤ 6*B*2^(k/2) := by
  let T := 2^(k/2)
  let h := 2^k
  have ht : 0 < T := by unfold T; positivity
  let s := (event X M h).filter (fun i => i ≤ j ∧ j < i+T)
  let off := fun b : ℕ => if b=0 ∨ b=3 then h else 2*h
  let gap := fun b : ℕ => if b=2 ∨ b=5 then 2*h else h
  let f := fun b i => if b < 3 then i-off b else M-i-off b
  let a := fun b => if b < 3 then j+1-T-off b else M-j-off b
  let u := fun b => s.filter (fun i => pairP (f b i) (gap b))
  have cover : s ⊆ (range 6).biUnion u := by
    intro i hi
    have b := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [mem_biUnion]
    rcases b with (b|b|b)|(b|b|b)
    · exact ⟨0,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
    · exact ⟨1,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
    · exact ⟨2,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
    · exact ⟨3,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
    · exact ⟨4,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
    · exact ⟨5,by decide,mem_filter.mpr ⟨hi,by simpa [f,off,gap] using b⟩⟩
  have one (b : ℕ) : (u b).card ≤ ((Ico (a b) (a b+T)).filter (fun m => pairP m (gap b))).card := by
    apply card_le_card_of_injOn (f b)
    · intro i hi
      obtain ⟨b,p⟩ := mem_filter.mp hi
      obtain ⟨c,d⟩ := (mem_filter.mp b).2
      rw [mem_coe,mem_filter,mem_Ico]
      refine ⟨?_,p⟩
      unfold a f; split <;> constructor <;> omega
    · intro i hi l hl eq
      have p := (mem_filter.mp hi).2.1.pos
      have q := (mem_filter.mp hl).2.1.pos
      unfold f at p q eq
      split_ifs at * <;> omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le))
    (sq_nonneg _)).trans
  rw [Nat.cast_sum,sum_mul]
  apply le_trans (b:=∑ _b ∈ range 6, B*2^(k/2))
  · refine sum_le_sum fun b _ => ?_
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (one b)) (sq_nonneg _)).trans
      (bt (a b) (gap b) (by unfold gap h; split <;> simp))
  rw [sum_const,card_range,nsmul_eq_mul]; norm_num; exact le_of_eq (by ring)

lemma jump_energy (N M X h T k : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 2*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (B : ℝ) (hb : 0 < B) (bt : BT B k)
    (heq : h = 2^k) (teq : T = 2^(k/2))
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, keepH X h i ^ 2) * ((k:ℝ)+1)^2 ≤
      6*B*(8*D+64)*N*h*(Real.log N)^2 := by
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
        have v := shift_haar N X h i j cut b p (by omega)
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
      6*B*T/((k:ℝ)+1)^2*((8*D+64)*N*h*(Real.log N)^2) := by
    apply a.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left allE (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ t).mpr (by
      rw [heq,teq,Nat.cast_pow,Nat.cast_ofNat]
      exact count_local M X k j B bt)) (gn j)
  field_simp at b
  linarith only [b]

lemma jump_mass (N M X h T k : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 2*h ≤ X)
    (ht : 0 < T) (ht2 : T^2 ≤ h) (B : ℝ) (hb : 0 < B) (bt : BT B k)
    (heq : h = 2^k) (teq : T = 2^(k/2))
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, |keepH X h i * keepH X h (M-i)|) * ((k:ℝ)+1)^2 ≤
      6*B*(8*D+64)*N*h*(Real.log N)^2 := by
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

lemma row_iff (X M h i : ℕ) (hi : i ∈ active X M) (cut : 2*h ≤ X) :
    i ∈ event X M h ↔
      (i.Prime ∧ (i-h).Prime ∨ (i-h).Prime ∧ (i-2*h).Prime ∨ i.Prime ∧ (i-2*h).Prime) ∨
      ((M-i).Prime ∧ (M-i-h).Prime ∨ (M-i-h).Prime ∧ (M-i-2*h).Prime ∨
        (M-i).Prime ∧ (M-i-2*h).Prime) := by
  have a := (mem_filter.mp hi).2
  rw [event,mem_filter,and_iff_right hi]
  simp only [two,pairP,show i-h+h=i by omega,
    show i-2*h+h=i-h by omega,show i-2*h+2*h=i by omega,
    show M-i-h+h=M-i by omega, show M-i-2*h+h=M-i-h by omega,show M-i-2*h+2*h=M-i by omega]
  tauto

theorem RH_two_layer (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X k : ℕ), 2 ≤ N → 2*2^k ≤ X →
      jumpsHB N X (2^k) * ((k:ℝ)+1)^2 ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,en⟩ := BlueCount.core_energy C hc.le s
  obtain ⟨B,hb,bt⟩ := all_BT
  refine ⟨12*B*(8*D+64),by positivity,?_⟩
  intro N X k hn cut
  have ht : (2^(k/2):ℕ)^2 ≤ 2^k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v (M : ℕ) (hm : M ≤ N) :
      stripMass X M (2^k) * ((k:ℝ)+1)^2 ≤ 6*B*(8*D+64)*N*((2^k:ℕ):ℝ)*(Real.log N)^2 :=
    jump_mass N M X _ _ k hn hm cut (by positivity) ht B hb (bt k) rfl rfl D hd (en N hn _)
  unfold jumpsHB
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [v N le_rfl,v (N-2^k) (by omega),v (N-2*2^k) (by omega),
    show 0 ≤ B*(8*D+64)*N*((2^k:ℕ):ℝ)*(Real.log N)^2 by positivity]

theorem RH_two_all (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X J : ℕ), 2 ≤ N → 2^J ≤ X →
      (∑ k ∈ range J, jumpsHB N X (2^k)) ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,t⟩ := RH_two_layer rh
  refine ⟨2*K,by positivity,?_⟩
  intro N X J hn hx
  let f (i : ℕ) := (2:ℝ)/((i:ℝ)+1)
  have nn : 0 ≤ K*N*(Real.log N)^2 := by positivity
  calc
    _ ≤ ∑ k ∈ range J, K*N*(Real.log N)^2 * (f k - f (k+1)) := by
      refine sum_le_sum fun k he => ?_
      have cut : 2*2^k ≤ X := by
        rw [← pow_succ']
        exact (Nat.pow_le_pow_right (by decide) (mem_range.mp he)).trans hx
      apply ((le_div_iff₀ (by positivity)).mpr (t N X k hn cut)).trans
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ nn
      unfold f
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub']
      have p : 0 ≤ f J := by unfold f; positivity
      rw [show f 0 = 2 by simp [f]]
      linarith only [mul_nonneg nn p]

end
end TriangleSharp.BlueDouble
#print axioms TriangleSharp.BlueDouble.row_iff
#print axioms TriangleSharp.BlueDouble.all_BT
#print axioms TriangleSharp.BlueDouble.RH_two_layer
#print axioms TriangleSharp.BlueDouble.RH_two_all
