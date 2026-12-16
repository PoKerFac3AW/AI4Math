import BlueHaarShort
import BlueCountRH
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueMask
noncomputable section
set_option maxHeartbeats 600000
open BlueTotal
abbrev Weight := ℕ → ℕ → ℕ → ℝ
def corrW (w : Weight) (X M h : ℕ) :=
  ∑ i ∈ range (M+1), w h M i * (keepH X h i * keepH X h (M-i))
def awayW (w : Weight) (X M h : ℕ) (S : ℕ → Finset ℕ) :=
  ∑ d ∈ range (2*h), ∑ e ∈ range (2*h),
    ∑ i ∈ active X M \ strip X M d e S, w h M i * (tap X h i d * tap X h (M-i) e)
def fullBand (w : Weight) (N X h : ℕ) :=
  (11*corrW w X N h + 8*corrW w X (N-h) h + 2*corrW w X (N-2*h) h)/(12*h)
def cutBand (w : Weight) (N X h : ℕ) (S : ℕ → Finset ℕ) :=
  (11*awayW w X N h S + 8*awayW w X (N-h) h S + 2*awayW w X (N-2*h) h S)/(12*h)

lemma expandW (w : Weight) (X M h : ℕ) (hh : 2*h ≤ X) :
    corrW w X M h = ∑ d ∈ range (2*h), ∑ e ∈ range (2*h),
      ∑ i ∈ active X M, w h M i * (tap X h i d * tap X h (M-i) e) := by
  have a : corrW w X M h = ∑ i ∈ active X M, w h M i * (keepH X h i * keepH X h (M-i)) := by
    unfold corrW active
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold keepH
    split_ifs <;> first | ring1 | omega
  rw [a]
  simp_rw [tap_sum X h _ hh,sum_mul_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable (w : Weight) (hw : ∀ h M i, |w h M i| ≤ 1)
include hw
lemma stripW (N X M h d e : ℕ) (S : ℕ → Finset ℕ) (hd : d < X) (he : e < X)
    (hm : M ≤ N) :
    |(∑ i ∈ active X M, w h M i * (tap X h i d * tap X h (M-i) e)) -
      ∑ i ∈ active X M \ strip X M d e S, w h M i * (tap X h i d * tap X h (M-i) e)| ≤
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
        rw [abs_mul]
        apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (hw h M i))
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


lemma shiftW (N X M k : ℕ) (S : ℕ → Finset ℕ) (hh : 2*2^k ≤ X)
    (hm : M ≤ N) (hm' : N ≤ M + 2*2^k) :
    |corrW w X M (2^k) - awayW w X M (2^k) S| ≤ (2:ℝ)^k * bill N k S := by
  rw [expandW w X M _ hh,awayW]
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
      exact stripW w hw N X M _ de.1 de.2 S (by omega) (by omega) hm
    _ ≤ _ := by
      rw [sum_comm,bill,mul_sum]
      refine sum_le_sum fun m hm0 => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc ((2:ℝ)^k)]
      exact mul_le_mul_of_nonneg_right (count_hits N M k m hm hm') (show 0 ≤ ((S m).card:ℝ)*(Real.log N)^2 by positivity)

lemma layerW (N X k : ℕ) (S : ℕ → Finset ℕ) (hh : 2*2^k ≤ X) :
    |fullBand w N X (2^k) - cutBand w N X (2^k) S| ≤ (7/4:ℝ) * bill N k S := by
  have a := abs_le.mp (shiftW w hw N X N k S hh le_rfl (by omega))
  have b := abs_le.mp (shiftW w hw N X (N-2^k) k S hh (by omega) (by omega))
  have c := abs_le.mp (shiftW w hw N X (N-2*2^k) k S hh (by omega) (by omega))
  unfold fullBand cutBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 12*((2^k:ℕ):ℝ)),
    div_le_iff₀ (by positivity),abs_le]
  push_cast
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem adaptiveW (N X J : ℕ) (S : ℕ → Finset ℕ) (hh : ∀ k < J, 2*2^k ≤ X) :
    (∑ k ∈ range J, |fullBand w N X (2^k) - cutBand w N X (2^k) S|) ≤
      21 * (∑ m ∈ range (N+1), ((S m).card:ℝ)) * (Real.log N)^2 := by
  apply (sum_le_sum (fun k hk => layerW w hw N X k S (hh k (mem_range.mp hk)))).trans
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

omit hw

open BlueCount
open Classical in
def choose (N X : ℕ) : Weight :=
  fun h M i => if kept N X h i (M-i) then 1 else 0

lemma choose_le (N X h M i : ℕ) : |choose N X h M i| ≤ 1 := by
  unfold choose
  split <;> norm_num

lemma rowW (N X h M i : ℕ) (hn : 2 ≤ N) (hi : i ≤ N) (hj : M-i ≤ N) :
    Real.log N * |keepH (2*X) h i * keepH (2*X) h (M-i) -
      choose N X h M i * (keepH (2*X) h i * keepH (2*X) h (M-i))| ≤
      h*(Real.log N)^2 + 4*(keepH (2*X) h i ^ 2 + keepH (2*X) h (M-i) ^ 2) +
      13*(Real.log N)^2*(defect X h i ^ 2 + defect X h (M-i) ^ 2) := by
  unfold choose
  split
  next => rw [one_mul,sub_self,abs_zero,mul_zero]; positivity
  next no => simpa [picked,no] using row_cost N X h i (M-i) hn hi hj

lemma corr_cost (N X M h : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : 2*h ≤ X)
    (hn : 2 ≤ N) (hm : M ≤ N) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    |kp (2*X) M h - corrW (choose N X) (2*X) M h| ≤ (2+20000*D)*N*h*Real.log N := by
  have u := log_lower N hn
  have l : 0 < Real.log N := by linarith
  apply le_of_mul_le_mul_left _ l
  unfold kp cv corrW
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) l.le).trans
  rw [mul_sum]
  apply (sum_le_sum fun i hi => rowW N X h M i hn
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hm) ((Nat.sub_le _ _).trans hm)).trans
  have rev (f : ℕ → ℝ) : (∑ i ∈ range (M+1), f (M-i)^2) = power2 f M := by
    unfold power2
    apply sum_bij (fun i _ => M-i)
    · intro i hi; simp
    · intro i hi j hj e; simp only [mem_range] at *; omega
    · intro i hi; refine ⟨M-i,?_,?_⟩ <;> simp only [mem_range] at * <;> omega
    · intros; rfl
  have a : power2 (keepH (2*X) h) M ≤ 4*(D*N*h*(Real.log N)^2) := by
    apply le_trans _ ((power_mono (haar (core 0) h) hm).trans
      ((power_haar _ _ _).trans (mul_le_mul_of_nonneg_left (en h) (by norm_num))))
    refine sum_le_sum fun i _ => ?_
    unfold keepH
    split
    · exact le_rfl
    · simp [sq_nonneg]
  have b := (power_mono (defect X h) hm).trans (defect_cost N X h hx hs ht hn D hd en)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum,
    sum_add_distrib,sum_add_distrib,rev (keepH (2*X) h),rev (defect X h)]
  have c : ((M+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show M+1 ≤ 2*N by omega)
  unfold power2 at a b ⊢
  linarith only [a,mul_le_mul_of_nonneg_right b (sq_nonneg (Real.log N)),
    mul_le_mul_of_nonneg_right c (show 0 ≤ h*(Real.log N)^2 by positivity),
    show 0 ≤ D*N*h*(Real.log N)^2 by positivity]

lemma bandW (N X h : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : 2*h ≤ X)
    (hn : 2 ≤ N) (hh : 0 < h) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    |primeHBand N (2*X) h - fullBand (choose N X) N (2*X) h| ≤ 2*(2+20000*D)*N*Real.log N := by
  have b (M : ℕ) (hm : M ≤ N) := abs_le.mp (corr_cost N X M h hx hs ht hn hm D hd en)
  have a := b N le_rfl
  have c := b (N-h) (by omega)
  have e := b (N-2*h) (by omega)
  unfold primeHBand fullBand
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (12:ℝ)*h by positivity),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [a.1,a.2,c.1,c.2,e.1,e.2]

theorem choose_transfer (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L J : ℕ, 2 ≤ N → 0 < L → N ≤ (2^L)^2 →
      L ≤ Nat.clog 2 N → J ≤ L →
      (∑ k ∈ range J, |primeHBand N (cutoffH L) (2^k) - fullBand (choose N (2^L)) N (2*2^L) (2^k)|)
        ≤ B*N*(Real.log N)^2 := by
  obtain ⟨D,hd,en⟩ := core_energy C hc s
  refine ⟨12*(2+20000*D),by positivity,?_⟩
  intro N L J hn hl hs hL hj
  have l := log_lower N hn
  have lp : 0 ≤ Real.log N := by linarith
  have b : (J:ℝ) ≤ 6*Real.log N := by
    have c : (J:ℝ) ≤ Nat.clog 2 N := by exact_mod_cast hj.trans hL
    linarith [layers N hn]
  rw [cutoffH,ite_eq_right hl.ne']
  calc
    _ ≤ ∑ _k ∈ range J, 2*(2+20000*D)*N*Real.log N := by
      refine sum_le_sum fun k hk => ?_
      have hh : 2*2^k ≤ 2^L := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) ((mem_range.mp hk).trans_le hj)
      exact bandW N _ _ (by
        have pp : 0 < 2^k := by positivity
        omega) hs hh hn
        (by positivity) D hd (en N hn)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (2+20000*D)*N*Real.log N by positivity)]


open BlueShort BlueWide BluePrimeGap

def drops (N J G H m : ℕ) := near N (2^J) G m ∪ BlueShort.slots N H m

theorem uniform_drops (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N X J G H : ℕ, Y ≤ N → 16 ≤ N →
    8*2^J ≤ N → 0 < G → G ≤ 2^J → 6*H ≤ N → (H:ℝ) ≤ 2*(Real.log N)^2 →
    (2:ℝ)^J*G ≤ N*(Real.log N)^2 → 2^J ≤ X →
    ∀ w : Weight, (∀ h M i, |w h M i| ≤ 1) →
    (∑ k ∈ range J, |fullBand w N X (2^k) - cutBand w N X (2^k) (drops N J G H)|) ≤
      K*N*(Real.log N)^2 := by
  obtain ⟨B,hb,Y,t⟩ := short_charge
  refine ⟨96768*C+3360+504*B,by positivity,Y,?_⟩
  intro N X J G H ny hn hh gp hg sh hsmall budget hx v hv
  have cut (k : ℕ) (hk : k < J) : 2*2^k ≤ X := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) hk).trans hx
  apply (adaptiveW v hv N X J _ cut).trans
  have a := charge N _ _ hn hh hg gp C hc s
  have b := t N H ny sh
  push_cast at a
  have c : (∑ m ∈ range (N+1), ((drops N J G H m).card:ℝ)) ≤
      (∑ m ∈ range (N+1), ((near N (2^J) G m).card:ℝ)) +
      (∑ m ∈ range (N+1), ((BlueShort.slots N H m).card:ℝ)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    exact_mod_cast card_union_le (near N (2^J) G m) (BlueShort.slots N H m)
  have l := log_lower N (by omega)
  have p : (1+Real.log N)^2 ≤ (3*Real.log N)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q : 9*(H:ℝ)+(1+Real.log N) ≤ 24*(Real.log N)^2 := by
    nlinarith [sq_nonneg (Real.log N-1/2)]
  linarith only [a,b,budget,mul_le_mul_of_nonneg_right c (sq_nonneg (Real.log N)),
    mul_le_mul_of_nonneg_left p (show 0 ≤ C*N by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ B*N by positivity)]

def joint (N L J G H : ℕ) := ∑ k ∈ range J,
  cutBand (choose N (2^L)) N (2*2^L) (2^k) (drops N J G H)

theorem RH_joint (rh : RiemannHypothesis) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N L J G H : ℕ, Y ≤ N → 16 ≤ N →
      admissible N L → N ≤ (2^L)^2 → J ≤ L → 8*2^J ≤ N → 0 < G → G ≤ 2^J →
      6*H ≤ N → (H:ℝ) ≤ 2*(Real.log N)^2 → (2:ℝ)^J*G ≤ N*(Real.log N)^2 →
      ((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 ≤ A*(Real.log N)^2 →
      |tri N raw raw - joint N L J G H| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨K,hk,t⟩ := wide_transfer C hc.le s
  obtain ⟨B,hb,v⟩ := choose_transfer C hc.le s
  obtain ⟨D,hd,Y,u⟩ := uniform_drops C hc.le s
  refine ⟨K+63*C*A+B+D,by positivity,Y,?_⟩
  intro N L J G H ny hn a hs ho hh gp hg sh hsmall budget scale
  have hl : 0 < L := by by_contra! z; rw [show L=0 by omega,pow_zero,one_pow] at hs; omega
  have cut (k : ℕ) (hk : k < J) : 2*2^k ≤ cutoffH L := by
    rw [cutoffH,ite_eq_right hl.ne']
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
  have r := (abs_sum_le_sum_abs _ _).trans (v N L J (by omega) hl hs a.2.2 ho)
  have xp : 2^J ≤ 2*2^L := by
    have e : (2:ℕ)^J ≤ 2^L := Nat.pow_le_pow_right (by decide) ho
    omega
  have d := (abs_sum_le_sum_abs _ _).trans
    (u N _ J G H ny hn hh gp hg sh hsmall budget xp _ (choose_le N (2^L)))
  rw [sum_sub_distrib] at r d
  unfold joint
  have g := mul_le_mul_of_nonneg_left scale (show 0 ≤ 63*C*N by positivity)
  rw [abs_le] at b r d ⊢
  constructor <;> linarith only [b.1,b.2,r.1,r.2,d.1,d.2,g]

end
end TriangleSharp.BlueMask
#print axioms TriangleSharp.BlueMask.adaptiveW
#print axioms TriangleSharp.BlueMask.choose_transfer
#print axioms TriangleSharp.BlueMask.uniform_drops
#print axioms TriangleSharp.BlueMask.RH_joint
