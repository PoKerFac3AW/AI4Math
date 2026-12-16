import BlueBrun
import BlueHaarMask
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueJump
noncomputable section
set_option maxHeartbeats 650000

abbrev BT (T : ℕ) := ∀ a : ℕ, (((Ico a (a+T)).filter Nat.Prime).card:ℝ) ≤ 100*T/Real.log T

def jump (M h i : ℕ) : Prop :=
  (i.Prime ∨ (i-h).Prime ∨ (i-2*h).Prime) ∨
  ((M-i).Prime ∨ (M-i-h).Prime ∨ (M-i-2*h).Prime)
instance (M h i : ℕ) : Decidable (jump M h i) := by unfold jump; infer_instance

def event (X M h : ℕ) := (active X M).filter (jump M h)

lemma reflected (X M h i : ℕ) (hi : i ∈ event X M h) : M-i ∈ event X M h := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨r,u,v⟩ := mem_filter.mp a
  have t := mem_range.mp r
  rw [event,mem_filter,active,mem_filter,mem_range,jump,show M-(M-i)=i by omega]
  exact ⟨⟨by omega,v,u⟩,Or.symm b⟩

lemma count_local (M X h T j : ℕ) (bt : BT T) (ht : 0 < T) :
    (((event X M h).filter (fun i => i ≤ j ∧ j < i+T)).card:ℝ) ≤
      6*(100*T/Real.log T) := by
  let s := (event X M h).filter (fun i => i ≤ j ∧ j < i+T)
  let f : ℕ → ℕ → ℕ := fun k i => if k < 3 then i-k*h else M-i-(k-3)*h
  let a := fun k => if k < 3 then j+1-T-k*h else M-j-(k-3)*h
  let t := fun k => s.filter (fun i => (f k i).Prime)
  have cover : s ⊆ (range 6).biUnion t := by
    intro i hi
    have b := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [mem_biUnion]
    rcases b with (b|b|b)|(b|b|b)
    · exact ⟨0,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
    · exact ⟨1,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
    · exact ⟨2,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
    · exact ⟨3,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
    · exact ⟨4,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
    · exact ⟨5,by decide,mem_filter.mpr ⟨hi,by simpa [f] using b⟩⟩
  have one (k : ℕ) : (t k).card ≤ ((Ico (a k) (a k+T)).filter Nat.Prime).card := by
    apply card_le_card_of_injOn (f k)
    · intro i hi
      obtain ⟨b,p⟩ := mem_filter.mp hi
      obtain ⟨c,d⟩ := (mem_filter.mp b).2
      apply mem_filter.mpr ⟨mem_Ico.mpr ?_,p⟩
      unfold a f; split <;> constructor <;> omega
    · intro i hi l hl eq
      have p := (mem_filter.mp hi).2.pos
      have q := (mem_filter.mp hl).2.pos
      unfold f at p q eq
      split_ifs at * <;> omega
  change ((s.card):ℝ) ≤ _
  apply (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun k _ => (Nat.cast_le.mpr (one k)).trans (bt _)))
  rw [sum_const,card_range,nsmul_eq_mul]; norm_num

lemma shift_haar (N X h i j : ℕ) (cut : 2*h ≤ X) (hi : X < i) (hj : i ≤ j) (hn : j ≤ N) :
    |keepH X h i - keepH X h j| ≤ 4*((j-i:ℕ):ℝ)*Real.log N := by
  let F := fun t => ∑ a ∈ Ioc 0 t, primeW 0 a
  have eq (a b : ℕ) (hab : a ≤ b) : (∑ n ∈ Ioc a b, primeW 0 n) = F b-F a := by
    unfold F
    rw [eq_sub_iff_add_eq',sum_Ioc_consecutive _ (Nat.zero_le _) hab]
  have diff (d : ℕ) (hd : d ≤ X) : |F (j-d)-F (i-d)| ≤ ((j-i:ℕ):ℝ)*Real.log N := by
    rw [← eq _ _ (by omega)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _n ∈ Ioc (i-d) (j-d), Real.log N)
    · refine sum_le_sum fun n hn' => ?_
      have b := mem_Ioc.mp hn'
      have v : vonMangoldt n ≤ Real.log N := vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show n ≤ N by omega)))
      have p : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      unfold primeW core
      split <;> rw [abs_le] <;> constructor <;> linarith
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show j-d-(i-d)=j-i by omega]
  rw [adjacent _ _ _ hi cut,adjacent _ _ _ (by omega) cut,
    eq (i-h) i (by omega),eq (i-2*h) (i-h) (by omega),
    eq (j-h) j (by omega),eq (j-2*h) (j-h) (by omega)]
  have a := abs_le.mp (diff 0 (by omega))
  simp only [Nat.sub_zero] at a
  have b := abs_le.mp (diff h (by omega))
  have c := abs_le.mp (diff (2*h) cut)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

lemma jump_energy (N M X h T : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 2*h ≤ X)
    (ht : 2 ≤ T) (ht2 : T^2 ≤ h) (bt : BT T)
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, keepH X h i ^ 2) * Real.log T ≤
      600*(8*D+64)*N*h*(Real.log N)^2 := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have t : 0 < Real.log T := by linarith [log_lower T ht]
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
      6*(100*T/Real.log T)*((8*D+64)*N*h*(Real.log N)^2) := by
    apply a.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left allE (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count_local M X h T j bt (by omega)) (gn j)
  field_simp at b
  linarith only [b]

lemma jump_mass (N M X h T : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (cut : 2*h ≤ X)
    (ht : 2 ≤ T) (ht2 : T^2 ≤ h) (bt : BT T)
    (D : ℝ) (hd : 0 ≤ D) (en : energy (core 0) N h ≤ D*N*h*(Real.log N)^2) :
    (∑ i ∈ event X M h, |keepH X h i * keepH X h (M-i)|) * Real.log T ≤
      600*(8*D+64)*N*h*(Real.log N)^2 := by
  have t : 0 < Real.log T := by linarith [log_lower T ht]
  apply le_trans _ (jump_energy N M X h T hn hm cut ht ht2 bt D hd en)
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

theorem RH_jumps (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℕ, ∀ (N X T J : ℕ) (B : ℝ),
      2 ≤ N → T₀ ≤ T → J ≤ Nat.clog 2 N → 2^J ≤ X → 0 ≤ B →
      Real.log N ≤ B*Real.log T →
      (∑ k ∈ (range J).filter (fun k => T^2 ≤ 2^k), jumpsHB N X (2^k))
        ≤ K*B*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,en⟩ := BlueCount.core_energy C hc.le s
  obtain ⟨Y,hy,bt⟩ := KcDev.IntervalSieve.brun_titchmarsh_1d
  refine ⟨7200*(8*D+64),by positivity,Y,?_⟩
  intro N X T J B hn ht hj hx hb hu
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have t : 0 < Real.log T := by linarith [log_lower T (by omega)]
  let S := (range J).filter (fun k => T^2 ≤ 2^k)
  have b (k : ℕ) (hk : k ∈ S) :
      jumpsHB N X (2^k) ≤ 1200*(8*D+64)*B*N*Real.log N := by
    obtain ⟨p,q⟩ := mem_filter.mp hk
    have cut : 2*2^k ≤ X := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by decide) (mem_range.mp p)).trans hx
    have v (M : ℕ) (hm : M ≤ N) : stripMass X M (2^k) * Real.log T ≤
        600*(8*D+64)*B*N*((2^k:ℕ):ℝ)*Real.log N*Real.log T := by
      apply (jump_mass N M X _ T hn hm cut (by omega) q (fun a => bt a T ht) D hd (en N hn _)).trans
      linarith only [mul_le_mul_of_nonneg_left hu
        (show 0 ≤ 600*(8*D+64)*N*((2^k:ℕ):ℝ)*Real.log N by positivity)]
    unfold jumpsHB
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ t
    linarith only [v N le_rfl,v (N-2^k) (by omega),v (N-2*2^k) (by omega),
      show 0 ≤ (8*D+64)*B*N*((2^k:ℕ):ℝ)*Real.log N*Real.log T by positivity]
  have a : (S.card:ℝ) ≤ 6*Real.log N := by
    have p : S.card ≤ J := (card_le_card (filter_subset _ _)).trans_eq (card_range J)
    linarith only [layers N hn,show (S.card:ℝ) ≤ Nat.clog 2 N by exact_mod_cast p.trans hj]
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ (8*D+64)*B*N*Real.log N by positivity)]

end
end TriangleSharp.BlueJump
#print axioms TriangleSharp.BlueJump.count_local
#print axioms TriangleSharp.BlueJump.shift_haar
#print axioms TriangleSharp.BlueJump.jump_mass
#print axioms TriangleSharp.BlueJump.RH_jumps
