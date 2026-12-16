import BlueHaarMask
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueNet
noncomputable section
open BlueCount
set_option maxHeartbeats 600000

def bin (Y z : ℝ) : ℕ := ⌊|z|/Y⌋₊
def ticket (Y z : ℝ) : ℤ := if 0 ≤ z then (bin Y z : ℤ) else -(bin Y z : ℤ)

lemma ticket_cost {Y : ℝ} (hy : 0 < Y) (z : ℝ) :
    |z - Y * ticket Y z| ≤ Y := by
  have a : (bin Y z:ℝ)*Y ≤ |z| := (le_div_iff₀ hy).mp (Nat.floor_le (by positivity))
  have b : |z| < ((bin Y z:ℝ)+1)*Y := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)
  unfold ticket
  split
  next h =>
    rw [abs_of_nonneg h] at a b
    push_cast
    rw [abs_le]; constructor <;> linarith
  next h =>
    rw [abs_of_neg (not_le.mp h)] at a b
    push_cast
    rw [abs_le]; constructor <;> linarith

def net (s : Finset ℕ) (f : ℕ → ℝ) (Y : ℝ) (b : ℕ) : ℤ :=
  let u := s.filter (fun i => bin Y (f i) = b)
  ((u.filter (fun i => 0 ≤ f i)).card:ℤ) - ((u.filter (fun i => f i < 0)).card:ℤ)

theorem histogram (s : Finset ℕ) (f : ℕ → ℝ) (Y : ℝ) :
    (∑ i ∈ s, ticket Y (f i)) =
      ∑ b ∈ s.image (fun i => bin Y (f i)), (b:ℤ)*net s f Y b := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun j => bin Y (f j)) hi)]
  refine sum_congr rfl fun b _ => ?_
  let t := s.filter (fun i => bin Y (f i) = b)
  change (∑ i ∈ t, ticket Y (f i)) = (b:ℤ)*
    (((t.filter (fun i => 0 ≤ f i)).card:ℤ)-((t.filter (fun i => f i < 0)).card:ℤ))
  rw [← sum_boole,← sum_boole,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : bin Y (f i) = b := (mem_filter.mp hi).2
  by_cases p : 0 ≤ f i
  · simp [ticket,h,p,not_lt.mpr p]
  · simp [ticket,h,p,not_le.mp p]

theorem exact_pair {Y a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (same : bin Y a = bin Y b) :
    ticket Y a + ticket Y b = 0 := by
  simp [ticket,ha.le,not_le.mpr hb,same]

theorem row_pair {Y a b : ℝ} (hy : 0 < Y) (ha : 0 < a) (hb : b < 0)
    (same : bin Y a = bin Y b) : |a+b| ≤ Y := by
  have v (z : ℝ) : Y*(bin Y z:ℝ) ≤ |z| ∧ |z| < Y*((bin Y z:ℝ)+1) := by
    rw [mul_comm Y,mul_comm Y]
    exact ⟨(le_div_iff₀ hy).mp (Nat.floor_le (by positivity)),(div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)⟩
  have c := v a
  have d := v b
  rw [same,abs_of_pos ha] at c
  rw [abs_of_neg hb] at d
  rw [abs_le]; constructor <;> linarith

def row (N X M h i : ℕ) := picked N X h i (M-i)
def tally (N X M h : ℕ) : ℤ :=
  ∑ i ∈ range (M+1), ticket (h*Real.log N) (row N X M h i)
def layer (N X h : ℕ) : ℤ :=
  11*tally N X N h + 8*tally N X (N-h) h + 2*tally N X (N-2*h) h
def total (N L J : ℕ) : ℤ := ∑ k ∈ range J, layer N (2^L) (2^k)

lemma tally_cost (N X M h : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (hh : 0 < h) :
    |signed N X M h - (h*Real.log N)*tally N X M h| ≤ 2*N*h*Real.log N := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  have u : 0 < h*Real.log N := by positivity
  unfold BlueCount.signed tally row
  rw [Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _i ∈ range (M+1), (h:ℝ)*Real.log N)
  · exact sum_le_sum fun i _ => ticket_cost u _
  rw [sum_const,nsmul_eq_mul,card_range]
  linarith only [mul_le_mul_of_nonneg_right (show ((M+1:ℕ):ℝ) ≤ 2*N by
    exact_mod_cast (show M+1 ≤ 2*N by omega)) u.le]

lemma layer_cost (N X h : ℕ) (hn : 2 ≤ N) (hh : 0 < h) :
    |signedBand N X h - Real.log N/12*layer N X h| ≤ 4*N*Real.log N := by
  have a := abs_le.mp (tally_cost N X N h hn le_rfl hh)
  have b := abs_le.mp (tally_cost N X (N-h) h hn (by omega) hh)
  have c := abs_le.mp (tally_cost N X (N-2*h) h hn (by omega) hh)
  unfold signedBand layer
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem total_cost (N L J : ℕ) (hn : 2 ≤ N) (hj : J ≤ Nat.clog 2 N) :
    |(∑ k ∈ range J, signedBand N (2^L) (2^k)) - Real.log N/12*total N L J|
      ≤ 24*N*(Real.log N)^2 := by
  have l : 0 < Real.log N := by linarith [log_lower N hn]
  unfold total
  rw [Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _k ∈ range J, 4*N*Real.log N)
  · exact sum_le_sum fun k _ => layer_cost _ _ _ hn (by positivity)
  rw [sum_const,nsmul_eq_mul,card_range]
  have a : (J:ℝ) ≤ 6*Real.log N := by
    linarith only [layers N hn,show (J:ℝ) ≤ Nat.clog 2 N by exact_mod_cast hj]
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ N*Real.log N by positivity)]

def TicketBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L → N ≤ (2^L)^2 →
    |(total N L L:ℝ)| ≤ C*N*Real.log N

theorem count_net : SignedCountBound ↔ TicketBound := by
  constructor
  · rintro ⟨K,hk,g⟩
    refine ⟨12*(K+24),by positivity,?_⟩
    intro N L hn a hs
    have t := abs_le.mp (total_cost N L L (by omega) a.2.2)
    have e := abs_le.mp (g N L hn a hs)
    have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ l <;> linarith only [t.1,t.2,e.1,e.2]
  · rintro ⟨K,hk,g⟩
    refine ⟨K/12+24,by positivity,?_⟩
    intro N L hn a hs
    have t := abs_le.mp (total_cost N L L (by omega) a.2.2)
    have e := abs_le.mp (g N L hn a hs)
    have l : 0 < Real.log N := by linarith [log_lower N (by omega)]
    rw [abs_le]
    constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_left e.1 l.le,mul_le_mul_of_nonneg_left e.2 l.le]

theorem RH_ticket_exact :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → TicketBound) := by
  rw [RH_signed_count_exact,count_net]

theorem tally_histogram (N X M h : ℕ) :
    tally N X M h =
      ∑ b ∈ (range (M+1)).image (fun i => bin (h*Real.log N) (row N X M h i)),
        (b:ℤ)*net (range (M+1)) (row N X M h) (h*Real.log N) b :=
  histogram _ _ _

theorem joint_ticket (rh : RiemannHypothesis) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N L J G H : ℕ, Y ≤ N → 16 ≤ N →
      admissible N L → N ≤ (2^L)^2 → J ≤ L → 8*2^J ≤ N → 0 < G → G ≤ 2^J →
      6*H ≤ N → (H:ℝ) ≤ 2*(Real.log N)^2 → (2:ℝ)^J*G ≤ N*(Real.log N)^2 →
      ((L-J:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^J))^2 ≤ A*(Real.log N)^2 →
      |BlueMask.joint N L J G H - Real.log N/12*total N L J| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨K,hk,t⟩ := BlueWide.wide_transfer C hc.le s
  obtain ⟨B,hb,v⟩ := signed_transfer C hc.le s
  obtain ⟨D,hd,Y,u⟩ := BlueMask.RH_joint rh A ha
  refine ⟨K+63*C*A+B+D+24,by positivity,Y,?_⟩
  intro N L J G H ny hn a hs ho hh gp hg sh hsmall budget scale
  have hl : 0 < L := by by_contra! z; rw [show L=0 by omega,pow_zero,one_pow] at hs; omega
  have cut (k : ℕ) (hk : k < J) : 2*2^k ≤ cutoffH L := by
    rw [cutoffH,ite_eq_right hl.ne']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have b := t N L J 0 (fun _ => ∅) (by omega) a ho (by simp) (by simp)
  have e : BlueWide.wide N L J (fun _ => ∅) =
      ∑ k ∈ range J, primeHBand N (cutoffH L) (2^k) := by
    apply sum_congr rfl
    intro k h
    have z := farHB_cost N _ _ 0 (fun _ => ∅) (cut k (mem_range.mp h)) (by positivity) (by simp)
    simp only [Nat.cast_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at z
    exact z.symm
  rw [e] at b
  have r := (abs_sum_le_sum_abs _ _).trans (v N L J (by omega) hl hs a.2.2 ho)
  have d := u N L J G H ny hn a hs ho hh gp hg sh hsmall budget scale
  have q := total_cost N L J (by omega) (ho.trans a.2.2)
  rw [sum_sub_distrib] at r
  have g := mul_le_mul_of_nonneg_left scale (show 0 ≤ 63*C*N by positivity)
  rw [abs_le] at b r d q ⊢
  constructor <;> linarith only [b.1,b.2,r.1,r.2,d.1,d.2,q.1,q.2,g]

end
end TriangleSharp.BlueNet
#print axioms TriangleSharp.BlueNet.row_pair
#print axioms TriangleSharp.BlueNet.exact_pair
#print axioms TriangleSharp.BlueNet.tally_histogram
#print axioms TriangleSharp.BlueNet.total_cost
#print axioms TriangleSharp.BlueNet.joint_ticket
#print axioms TriangleSharp.BlueNet.RH_ticket_exact
