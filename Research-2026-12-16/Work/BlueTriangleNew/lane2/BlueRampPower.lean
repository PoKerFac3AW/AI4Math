import BlueRamp
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def rampLoss (N n : ℕ) := ramp N n * nonprimeTop N n

lemma ramp_row (N i : ℕ) (hn : 16 ≤ N) (hi : i ≤ N) :
    0 ≤ rampLoss N i ∧ rampLoss N i ≤ loss 0 i := by
  obtain ⟨a,b⟩ := nonprime_top_row N i hn hi
  exact ⟨mul_nonneg (ramp_ok N i).1 a,(mul_le_of_le_one_left a (ramp_ok N i).2).trans b⟩

theorem ramp_loss_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ N X h : ℕ, 16 ≤ N →
    power2 (fun i => if X < i then haar (rampLoss N) h i else 0) N ≤ C*N*h := by
  obtain ⟨A,ha,he⟩ := loss_mass
  refine ⟨4*A^2,by positivity,?_⟩
  intro N X h hn
  let g := fun i => if i ≤ N then rampLoss N i else 0
  have p (i : ℕ) : 0 ≤ g i := by
    unfold g
    split
    next q => exact (ramp_row N i hn q).1
    next => exact le_rfl
  have a : (∑ i ∈ Icc 1 N, g i) ≤ A*Real.sqrt N := by
    rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]
    apply le_trans _ (show (∑ i ∈ Ioc 0 N, loss 0 i) ≤ A*Real.sqrt N by simpa using he N 0)
    refine sum_le_sum fun i hi => ?_
    have u := (mem_Ioc.mp hi).2
    unfold g
    rw [ite_eq_left u]
    exact (ramp_row N i hn u).2
  have e : energy (rampLoss N) N h = energy g N h := by
    unfold energy
    refine sum_congr rfl fun i _ => ?_
    congr 1
    unfold win
    exact sum_congr rfl fun j hj => by simp [g,(mem_Icc.mp hj).2]
  have t := pow_le_pow_left₀ (sum_nonneg fun i _ => p i) a 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at t
  apply le_trans (b:=power2 (haar (rampLoss N) h) N)
  · refine sum_le_sum fun i _ => ?_
    by_cases q : X < i <;> simp [q,sq_nonneg]
  apply (power_haar _ _ _).trans
  rw [e]
  linarith only [mass_energy N h g p,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) h)]

lemma ramp_square (N X h i : ℕ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2)
    (hx : 2*h ≤ X) (hiN : i ≤ N) :
    clipH (rampΛ N) X h i ^2 ≤
      8/(Real.log N)^2 * rawClipped X h i ^2 + 2048*h := by
  have lv : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have pos : 0 ≤ 8/(Real.log N)^2 * rawClipped X h i ^2 := by positivity
  by_cases t : X < i
  · rw [clipH,ite_eq_left t]
    by_cases u : N/2 < i
    · rw [rawClipped,ite_eq_left t]
      obtain ⟨a,_,_,b⟩ := primeRatio_spec N i hn u hiN
      have z : slope N i ≤ 2/Real.log N :=
        (mul_le_of_le_one_left a (ramp_ok N i).2).trans ((le_div_iff₀ lv).mpr b)
      have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (ramp_ok N i).1 a) z 2)
        (sq_nonneg (haar raw h i))
      rw [div_pow] at v
      change slope N i ^2 * _ ≤ _ at v
      have w := pow_le_pow_left₀ (abs_nonneg _) (ramp_normal N h i hn u (by omega) hiN) 2
      rw [sq_abs] at w
      have q : (32*(h:ℝ)^2/N)^2 ≤ 1024*h := by
        rw [div_pow,div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right (show (h:ℝ)^3 ≤ (N:ℝ)^2 by exact_mod_cast hh)
          (Nat.cast_nonneg (α:=ℝ) h)]
      have g := w.trans q
      simp only [div_eq_mul_inv] at v ⊢
      linarith [sq_nonneg (haar (rampΛ N) h i - 2*slope N i*haar raw h i)]
    · rw [haar_offsets' _ _ _ (by omega),sum_eq_zero (fun d hd => by
        simp [rampΛ,shellΛ,show ¬ N/2 < i-d by omega,show ¬ N/2 < i-h-d by omega])]
      norm_num; positivity
  · rw [clipH,ite_eq_right t]
    norm_num; positivity

theorem ramp_energy (N X h : ℕ) (C : ℝ) (hn : 16 ≤ N) (hh : h^3 ≤ N^2) (hp : 0 < h)
    (hx : 2*h ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (clipH (rampΛ N) X h) N ≤ (4096+9216*C)*N*h := by
  have e : power2 (rawClipped X h) N ≤ 128*C*(1+Real.log N)^2*N*h := by
    have j := J_window N N (by omega) le_rfl C hc (from_integral C s) h
    rw [min_eq_left (by by_contra! u; nlinarith [Nat.pow_lt_pow_left u (by decide : 2≠0),Nat.pow_le_pow_right hp (show 2≤3 by decide)] : h ≤ N)] at j
    have p := BlueMobius.haar_step N X h
    have z : 0 ≤ energy raw N (2*h) := by unfold energy; positivity
    linarith
  have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
  have g : 8/Real.log N^2 * power2 (rawClipped X h) N ≤ 9216*C*N*h := by
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 8/(Real.log N)^2)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have u := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log N)
      (by linarith [log_lower N (by omega)] : 1+Real.log N ≤ 3*Real.log N) 2
    linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ C*N*h by positivity)]
  apply (sum_le_sum (s:=range (N+1)) (fun i hi => ramp_square N X h i hn hh hx
    (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold power2 at g
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have n2 : (1:ℝ) ≤ h := by exact_mod_cast hp
  nlinarith

def rampFocus (N X h i : ℕ) :=
  ∑ p ∈ apex N, ramp N p * clippedPacket N X p h i

lemma ramp_total (N n : ℕ) (hn : 1 ≤ n) (hi : n ≤ N) :
    (∑ p ∈ apex N, ramp N p * spike N p n) = rampΛ N n - rampLoss N n := by
  rw [rampΛ,rampLoss,← mul_sub,← spike_total N n hn hi,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  by_cases d : p ∣ n
  · rw [apex_fact N p n hp hi hn d]
  · simp [spike,d]

lemma ramp_focus_exact (N X h i : ℕ) (hi : i ≤ N) (hx : 2*h ≤ X) :
    rampFocus N X h i = clipH (rampLoss N) X h i - clipH (rampΛ N) X h i := by
  unfold rampFocus
  by_cases t : X < i
  · have e (f : ℕ → ℝ) : haar f h i = ∑ d ∈ range h, (f (i-d) - f (i-h-d)) := by
      rw [haar,box_offsets _ _ _ (by omega),box_offsets _ _ _ (by omega),sum_sub_distrib]
    have z (p : ℕ) (hp : p ∈ apex N) :
        ramp N p * clippedPacket N X p h i =
          -∑ d ∈ range h, (ramp N p * spike N p (i-d) - ramp N p * spike N p (i-h-d)) := by
      rw [apex_single _ _ _ _ _ hp hi hx,peak,ite_eq_left t,e,mul_neg,mul_sum]
      simp only [mul_sub]
    rw [sum_congr rfl z]
    simp only [clipH,ite_eq_left t,e,sum_neg_distrib]
    rw [sum_comm,← sum_neg_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    rw [sum_sub_distrib,ramp_total N (i-d) (by omega) (by omega),
      ramp_total N (i-h-d) (by omega) (by omega)]
    ring
  · simp [clippedPacket,clipH,t]

def retain (N q : ℕ) : ℝ := if q ∈ apex N then 1-ramp N q else 1

def rampCross (N X M h P Q T G : ℕ) :=
  ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
    retain N q * retain N r * pairMask N X M h Q T G q r

lemma ramp_split (N X M h P Q T G : ℕ)
    (hp : P ≤ N/2) (hq : Q ≤ N/2) (ht : T ≤ N/2) (hm : M ≤ N) (hx : 2*h ≤ X) :
    pruned N X M h P Q T G - rampCross N X M h P Q T G =
      2*cv (rampFocus N X h) (packSum N X h (Ioc P N)) M := by
  let f := fun q r => if q ∈ apex N then ramp N q * packCv N X M h q r else 0
  let s := Ioc P N
  have eq : (∑ q ∈ s, ∑ r ∈ s, f q r) =
      cv (rampFocus N X h) (packSum N X h s) M := by
    have sub : apex N ⊆ s := fun i hi =>
      mem_Ioc.mpr ⟨hp.trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1,(mem_Ioc.mp (mem_filter.mp hi).1).2⟩
    rw [← sum_subset sub (fun q hq hq' => by simp [f,hq'])]
    unfold cv rampFocus packSum
    simp_rw [sum_mul_sum]
    rw [sum_comm (s:=range (M+1))]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_comm (s:=range (M+1))]
    simp [f,hq,packCv,cv,mul_sum,mul_assoc]
  simp only [pruned,rampCross,← sum_sub_distrib]
  calc
    _ = ∑ q ∈ s, ∑ r ∈ s, (f q r + f r q) := by
      refine sum_congr rfl fun q hq' => sum_congr rfl fun r hr' => ?_
      change pairMask N X M h Q T G q r - _ = _
      have qmem : q ∈ Icc 1 N := by have := mem_Ioc.mp hq';simp;omega
      have rmem : r ∈ Icc 1 N := by have := mem_Ioc.mp hr';simp;omega
      by_cases a : q ∈ apex N
      · rw [apex_pair _ _ _ _ _ _ _ _ _ a rmem hq ht hm hx]
        by_cases b : r ∈ apex N
        · simp [f,a,b,retain,apex_zero _ _ _ _ _ _ b a hm hx,apex_zero _ _ _ _ _ _ a b hm hx,apex_pair _ _ _ _ _ _ _ _ _ a rmem hq ht hm hx]
        · simp [f,a,b,retain,apex_pair _ _ _ _ _ _ _ _ _ a rmem hq ht hm hx] <;> ring
      by_cases b : r ∈ apex N
      · have symm : pairMask N X M h Q T G q r = pairMask N X M h Q T G r q := by
          simp only [pairMask, max_comm q r,Nat.mul_comm q r,ne_comm (a:=q) (b:=r),
            show (∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r) ↔ (∃ p ∈ bigP N G, p ∣ r ∧ p ∣ q) by
              constructor <;> rintro ⟨p,hp,a,b⟩ <;> exact ⟨p,hp,b,a⟩,
            show packCv N X M h q r = packCv N X M h r q from cv_swap _ _ _]
        rw [symm,apex_pair _ _ _ _ _ _ _ _ _ b qmem hq ht hm hx]
        simp [f,a,b,retain,symm,apex_pair _ _ _ _ _ _ _ _ _ b qmem hq ht hm hx] <;> ring
      simp [a,b,f,retain]
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun q r => f r q),eq,two_mul]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.ramp_split
#print axioms TriangleSpectrum.ramp_energy
