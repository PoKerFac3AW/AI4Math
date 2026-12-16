import BlueBackdrop
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def flag (N m n : ℕ) : ℝ := if N/m < n ∧ n.Prime then 1 else 0
def headW (N m n : ℕ) := Real.log ((N:ℝ)/n) * flag N m n

lemma head_single (N m i j h : ℕ) (hm : 2 ≤ m)
    (ji : j ≤ i) (hi : i ≤ N) (hj : i ≤ j+2*h) :
    |headW N m j - Real.log ((N:ℝ)/i)*flag N m j| ≤ 2*m*h/(N:ℝ) := by
  by_cases z : N/m < j ∧ j.Prime
  · have jp := z.2.pos
    have jt : N < j*m := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp z.1
    have ip := jp.trans_le ji
    have np := ip.trans_le hi
    rw [headW,flag,ite_eq_left z,mul_one,mul_one,Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      show Real.log N-Real.log j-(Real.log N-Real.log i)=Real.log i-Real.log j by ring,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr ji)))]
    have x := Real.log_le_sub_one_of_pos (show (0:ℝ)< i/j by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at x
    apply x.trans
    have q : (i:ℝ) ≤ j+2*h := by exact_mod_cast hj
    have t : (N:ℝ) ≤ j*m := by exact_mod_cast jt.le
    field_simp
    linarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) h)]
  · rw [headW,flag,ite_eq_right z,mul_zero,mul_zero,sub_zero,abs_zero]
    positivity

lemma head_sq (N m X h i : ℕ) (hm : 2 ≤ m) (hh : h^2 ≤ N) (hx : 2*h ≤ X)
    (hi : i ≤ N) : clipH (headW N m) X h i ^2 ≤
      2*(m:ℝ)^2*(haar (flag N m) h i)^2 + 32*(m:ℝ)^2 := by
  by_cases t : X < i
  · have ip : 0 < i := by omega
    have np := ip.trans_le hi
    rw [clipH,ite_eq_left t]
    by_cases z : N/m < i
    · have l : 0 ≤ Real.log ((N:ℝ)/i) :=
        Real.log_nonneg ((one_le_div (by positivity : (0:ℝ)< i)).mpr (Nat.cast_le.mpr hi))
      have u : Real.log ((N:ℝ)/i) ≤ m := by
        have v : (N:ℝ)/i ≤ m := (div_le_iff₀ (by positivity)).mpr (by
          rw [mul_comm]; exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp z).le)
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<N/i by positivity)]
      have w : |haar (headW N m) h i - Real.log ((N:ℝ)/i)*haar (flag N m) h i| ≤ 4*m := by
        rw [haar_offsets' _ _ _ (by omega),haar_offsets' _ _ _ (by omega),mul_sum,← sum_sub_distrib]
        apply (abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _ ∈ range h, (4:ℝ)*m*h/N := by
            refine sum_le_sum fun d hd => ?_
            have := mem_range.mp hd
            have a := abs_le.mp (head_single N m i (i-d) h hm (by omega) hi (by omega))
            have b := abs_le.mp (head_single N m i (i-h-d) h hm (by omega) hi (by omega))
            simp only [div_eq_mul_inv] at a b ⊢
            rw [abs_le]; constructor <;> linarith
          _ ≤ _ := by
            rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_right (show (h:ℝ)^2 ≤ N by exact_mod_cast hh)
              (Nat.cast_nonneg (α:=ℝ) m)]
      have v := pow_le_pow_left₀ (abs_nonneg _) w 2
      rw [sq_abs] at v
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l u 2)
        (sq_nonneg (haar (flag N m) h i)),
        sq_nonneg (haar (headW N m) h i - 2*Real.log ((N:ℝ)/i)*haar (flag N m) h i)]
    · rw [haar_offsets' _ _ _ (by omega),sum_eq_zero (fun d _ => by
        simp [headW,flag,show ¬ N/m < i-d by omega,show ¬ N/m < i-h-d by omega])]
      norm_num;positivity
  · rw [clipH,ite_eq_right t];norm_num;positivity

lemma head_power (N m X h : ℕ) (D : ℝ) (hm : 2 ≤ m) (hp : 0 < h) (hh : h^2 ≤ N)
    (hx : 2*h ≤ X) (flagP : power2 (haar (flag N m) h) N ≤ D*N*h) :
    power2 (clipH (headW N m) X h) N ≤ (2*D+64)*m^2*N*h := by
  apply (sum_le_sum (s:=range (N+1)) (fun i hi => head_sq N m X h i hm hh hx
    (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by nlinarith)
  have n2 : (N:ℝ)+1 ≤ 2*N*h := by nlinarith
  unfold power2 at flagP
  linarith [mul_le_mul_of_nonneg_right n2 (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left flagP (sq_nonneg (m:ℝ))]

open BlueMobius
def spread (N m k i : ℕ) : ℝ := if k ∣ i then flag N m (i/k) else 0

def blend (N m i : ℕ) := headW N m i +
  ∑ k ∈ Ico 2 m, vonMangoldt k * spread N m k i

theorem upper_reindex (N m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) (hi : n ≤ N) :
    (∑ p ∈ upperSet N m, spike N p n) = blend N m n := by
  let w (k : ℕ) := if k=1 then Real.log ((N:ℝ)/n) else vonMangoldt k
  have aux : (∑ p ∈ upperSet N m, spike N p n) =
      ∑ k ∈ Ico 1 m, w k * spread N m k n := by
    have left : (∑ p ∈ upperSet N m, spike N p n) =
        ∑ p ∈ (upperSet N m).filter (fun p => p ∣ n), spike N p n := by
      rw [sum_filter]
      refine sum_congr rfl fun p hp => ?_
      by_cases t : p ∣ n <;> simp [t,spike]
    have right : (∑ k ∈ Ico 1 m, w k * spread N m k n) =
        ∑ k ∈ (Ico 1 m).filter (fun k => k ∣ n ∧ n/k ∈ upperSet N m), w k := by
      rw [sum_filter]
      refine sum_congr rfl fun k hk => ?_
      have k1 := (mem_Ico.mp hk).1
      have nk := (Nat.div_le_self n k).trans hi
      by_cases t : k ∣ n
      · have z := Nat.div_pos (Nat.le_of_dvd hn t) k1
        simp [spread,flag,t,upperSet,bigP,mem_Icc,nk,z,Nat.succ_le_iff,and_comm]
      · simp [t,spread]
    rw [left,right]
    refine sum_bij' (fun p _ => n/p) (fun k _ => n/k) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨c,d,e⟩ := mem_filter.mp a
      have v := Nat.div_pos (Nat.le_of_dvd hn b) d.pos
      have u : n/p < m := (Nat.div_lt_iff_lt_mul d.pos).mpr (hi.trans_lt
        (by rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp e))
      have z : n/(n/p) = p := Nat.div_div_self b hn.ne'
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨v,u⟩,Nat.div_dvd_of_dvd b,z.symm ▸ a⟩
    · intro k hk
      obtain ⟨a,b,c⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨c,Nat.div_dvd_of_dvd b⟩
    · intro p hp;exact Nat.div_div_self (mem_filter.mp hp).2 hn.ne'
    · intro k hk;exact Nat.div_div_self (mem_filter.mp hk).2.1 hn.ne'
    · intro p hp
      have d := (mem_filter.mp hp).2
      rw [spike,ite_eq_left d]
      unfold w
      split
      · rename_i t
        have u := Nat.mul_div_cancel' d
        rw [t,mul_one] at u;rw [u]
      · rfl
  rw [aux,show Ico 1 m = insert 1 (Ico 2 m) by ext k;simp;omega,sum_insert (by simp)]
  unfold blend
  congr 1
  · simp [w,spread,headW]
  · refine sum_congr rfl fun k hk => ?_
    have t := (mem_Ico.mp hk).1
    simp [w,show k ≠ 1 by omega]

lemma rough_reindex (N m : ℕ) (hs : N < (N/m+1)^2) (f : ℕ → ℝ) :
    (∑ q ∈ rough N m, f q) = ∑ p ∈ upperSet N m, ∑ q ∈ multset N p, f q := by
  unfold rough multset
  simp_rw [sum_filter]
  rw [sum_comm (s:=upperSet N m)]
  refine sum_congr rfl fun q hq => ?_
  by_cases t : ∃ p ∈ upperSet N m, p ∣ q
  · rw [ite_eq_left t]
    obtain ⟨p,hp,d⟩ := t
    rw [sum_eq_single_of_mem p hp]
    · rw [ite_eq_left d]
    · intro r hr he
      exact ite_eq_right fun e => he (big_unique N _ q r p hs (mem_Icc.mp hq).1
        (mem_Icc.mp hq).2 hr hp e d)
  · rw [ite_eq_right t]
    exact (sum_eq_zero fun p hp => ite_eq_right fun e => t ⟨p,hp,e⟩).symm

theorem blend_exact (N X h m i : ℕ) (hm : 2 ≤ m) (hs : N < (N/m+1)^2)
    (hx : 2*h ≤ X) (hi : i ≤ N) :
    packSum N X h (rough N m) i = -clipH (blend N m) X h i - backdrop N X h m i := by
  rw [packSum,rough_reindex _ _ hs]
  have e (p : ℕ) (hp : p ∈ upperSet N m) :
      (∑ q ∈ multset N p, clippedPacket N X q h i) = -peak N X p h i - baseCut N X p h i := by
    obtain ⟨_,pr,c⟩ := mem_filter.mp hp
    exact grouped_packets N X p h i pr (hs.trans_le (Nat.pow_le_pow_left c 2)) hx hi
  rw [sum_congr rfl e,sum_sub_distrib,sum_neg_distrib,backdrop]
  congr 2
  by_cases u : X < i
  · have v (f : ℕ → ℝ) := haar_offsets' f h i (by omega)
    simp only [peak,clipH,ite_eq_left u,v]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    rw [sum_sub_distrib,upper_reindex _ _ _ hm (by omega) (by omega),
      upper_reindex _ _ _ hm (by omega) (by omega)]
  · simp [peak,clipH,u]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.blend_exact
