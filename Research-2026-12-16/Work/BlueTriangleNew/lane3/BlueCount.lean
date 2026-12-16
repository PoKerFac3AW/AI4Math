import TriangleHaarFar
open Finset ArithmeticFunction BlueCenteredPhysical
namespace TriangleSharp.BlueCount
noncomputable section
set_option maxHeartbeats 800000

def countW (i t : ℕ) : ℝ :=
  (((range t).filter fun d => (i-d).Prime).card:ℝ) -
    ∑ d ∈ range t, (Real.log (i-d:ℕ))⁻¹
def weight (i d : ℕ) : ℝ := Real.log i / Real.log (i-d:ℕ) - 1
def inc (i d : ℕ) : ℝ := weight i (d+1) - weight i d
def error (i t : ℕ) : ℝ := Real.log i * countW i t - boxW (core 0) t i
def offset (i t : ℕ) : ℝ := ∑ d ∈ range t, core 0 (i-d)

lemma off_box (i t : ℕ) (ht : t ≤ i) : offset i t = boxW (core 0) t i := by
  unfold offset boxW win
  rw [← sum_filter]
  apply sum_bij (fun d _ => i-d)
  · intro d hd; simp only [mem_range,mem_filter,mem_Icc] at *; omega
  · intro d hd e he h; simp only [mem_range] at *; omega
  · intro p hp; refine ⟨i-p,?_,?_⟩ <;> simp only [mem_filter,mem_range,mem_Icc] at * <;> omega
  · intros; rfl

lemma err_abel (i t : ℕ) (ht : t+2 ≤ i) :
    error i t = ∑ d ∈ range t, inc i d * (boxW (core 0) t i - boxW (core 0) (d+1) i) := by
  have w0 : weight i 0 = 0 := by
    have l : 0 < Real.log i := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
    simp [weight,div_self l.ne']
  have z : error i t = ∑ d ∈ range t, weight i d * core 0 (i-d) := by
    unfold error countW
    rw [← off_box i t (by omega),← sum_boole,← sum_sub_distrib,mul_sum,offset,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have h := mem_range.mp hd
    have l : 0 < Real.log (i-d:ℕ) := Real.log_pos (by exact_mod_cast (show 1 < i-d by omega))
    unfold weight core
    by_cases p : (i-d).Prime
    · rw [ite_eq_left p,ite_eq_left ⟨p,by omega⟩,vonMangoldt_apply_prime p]
      field_simp
    · rw [ite_eq_right p,ite_eq_right (fun e => p e.1)]
      ring
  have tel := sum_range_sub (fun d => weight i d * offset i d) t
  have e : (∑ d ∈ range t, (weight i (d+1)*offset i (d+1) - weight i d*offset i d)) =
      (∑ d ∈ range t, inc i d * boxW (core 0) (d+1) i) + error i t := by
    rw [z,← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have h := mem_range.mp hd
    rw [← off_box i (d+1) (by omega)]
    unfold inc offset
    rw [sum_range_succ]; ring
  rw [e,w0,zero_mul,sub_zero,off_box i t (by omega)] at tel
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,inc_def_aux]
  linarith
where
  inc_def_aux : ∑ d ∈ range t, inc i d = weight i t := by
    unfold inc
    rw [sum_range_sub]
    have l : 0 < Real.log i := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
    simp [weight,div_self l.ne']


lemma inc_small (N X i d : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2)
    (hi : 2*X < i) (hn : i ≤ N) (hd : d < X) :
    0 ≤ inc i d ∧ inc i d * (X*Real.log N) ≤ 4 := by
  let a := i-(d+1)
  let b := i-d
  have xa : X ≤ a := by unfold a; omega
  have ab : b = a+1 := by unfold a b; omega
  have pa : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have pb : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have pi : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have la := Real.log_pos pa
  have lb := Real.log_pos pb
  have li := Real.log_pos pi
  have lab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by exact_mod_cast (show a ≤ b by omega))
  have lin : Real.log i ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have ln := li.trans_le lin
  have low : Real.log N ≤ 2*Real.log a := by
    have e := Real.log_le_log (by exact_mod_cast (show 0 < N by omega) : (0:ℝ)<N)
      (show (N:ℝ) ≤ (a:ℝ)^2 by exact_mod_cast (hs.trans (Nat.pow_le_pow_left xa 2)))
    simpa using e
  have g : X*(Real.log b-Real.log a) ≤ 1 := by
    have v := Real.log_le_sub_one_of_pos (show 0 < (b:ℝ)/a by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at v
    apply (mul_le_mul_of_nonneg_right (show (X:ℝ) ≤ a by exact_mod_cast xa) (sub_nonneg.mpr lab)).trans
    apply (mul_le_mul_of_nonneg_left v (by positivity)).trans
    rw [ab,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have e : inc i d = Real.log i * (Real.log b-Real.log a)/(Real.log a*Real.log b) := by
    change (Real.log i / Real.log a-1)-(Real.log i / Real.log b-1) = _
    field_simp
    ring
  rw [e]
  refine ⟨div_nonneg (mul_nonneg li.le (sub_nonneg.mpr lab)) (by positivity),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have e1 := mul_le_mul_of_nonneg_left g (show 0 ≤ Real.log i * Real.log N by positivity)
  have e2 := mul_le_mul (lin.trans low) (show Real.log N ≤ 2*Real.log b by linarith) ln.le
    (by positivity)
  linarith

def clippedErr (X t i : ℕ) := if 2*X < i then error i t else 0

lemma point_cost (N X t i : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (hn : i ≤ N) (ht : t ≤ X) :
    (clippedErr X t i * (X*Real.log N))^2 ≤
      (t:ℝ)*∑ d ∈ range t, 32*(boxW (core 0) t i ^ 2 + boxW (core 0) (d+1) i ^ 2) := by
  unfold clippedErr
  split
  next hi =>
    rw [err_abel i t (by omega),sum_mul]
    apply sq_sum_le_card_mul_sum_sq.trans
    rw [card_range]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun d hd => ?_
    obtain ⟨a,b⟩ := inc_small N X i d hx hs hi hn ((mem_range.mp hd).trans_le ht)
    let u := boxW (core 0) t i
    let v := boxW (core 0) (d+1) i
    change (inc i d*(u-v)*(X*Real.log N))^2 ≤ 32*(u^2+v^2)
    have n := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
    have c := pow_le_pow_left₀ (by positivity) b 2
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg (u-v)),sq_nonneg (u+v)]
  next => simp only [zero_mul,zero_pow (by decide : 2 ≠ 0)]; positivity


lemma cost_range (N X t : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : t ≤ X)
    (hn : 2 ≤ N) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    power2 (clippedErr X t) N ≤ 64*D*N*t := by
  have n := log_lower N hn
  have hl : 0 < Real.log N := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < ((X:ℝ)*Real.log N)^2 by positivity)
  unfold power2
  rw [sum_mul]
  simp_rw [← mul_pow]
  apply (sum_le_sum (fun i hi => point_cost N X t i hx hs
    (Nat.le_of_lt_succ (mem_range.mp hi)) ht)).trans
  rw [← mul_sum,sum_comm]
  have l (s : ℕ) (h : s ≤ t) : (∑ i ∈ range (N+1), boxW (core 0) s i ^ 2) ≤
      D*N*t*(Real.log N)^2 := by
    have eq : (∑ i ∈ range (N+1), boxW (core 0) s i ^ 2) = energy (core 0) N s := by
      unfold energy
      refine sum_congr rfl fun i hi => ?_
      rw [box_eq _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [eq]
    exact (en _).trans (by gcongr)
  calc
    _ ≤ (t:ℝ)*∑ _d ∈ range t, 64*D*N*t*(Real.log N)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun d hd => ?_
      rw [← mul_sum,sum_add_distrib]
      linarith only [l t le_rfl,l (d+1) (mem_range.mp hd)]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have v : (t:ℝ)^2 ≤ (X:ℝ)^2 := by gcongr
      linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ D*N*t*(Real.log N)^2 by positivity)]

def delta (X h i : ℕ) := if 2*X < i then 2*countW i h - countW i (2*h) else 0
def model (X h i : ℕ) := Real.log i * delta X h i
def defect (X h i : ℕ) := model X h i - keepH (2*X) h i

lemma eq_defect (X h i : ℕ) (ht : 2*h ≤ X) :
    defect X h i = 2*clippedErr X h i - clippedErr X (2*h) i := by
  unfold defect model delta clippedErr keepH
  by_cases hi : 2*X < i
  · simp only [ite_eq_left hi,error,haar]
    have v : boxW (core 0) (2*h) i = boxW (core 0) h i + boxW (core 0) h (i-h) := by
      rw [← off_box _ _ (by omega),← off_box _ _ (by omega),← off_box _ _ (by omega)]
      unfold offset
      rw [two_mul, sum_range_add]
      simp_rw [Nat.sub_sub]
    rw [v]; ring
  · simp [hi]

lemma defect_cost (N X h : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : 2*h ≤ X)
    (hn : 2 ≤ N) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    power2 (defect X h) N ≤ 768*D*N*h := by
  calc
    _ ≤ ∑ i ∈ range (N+1), (8*clippedErr X h i ^2 + 2*clippedErr X (2*h) i ^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [eq_defect _ _ _ ht]
      linarith only [sq_nonneg (2*clippedErr X h i+clippedErr X (2*h) i)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have a := cost_range N X h hx hs (by omega) hn D hd en
      have b := cost_range N X (2*h) hx hs ht hn D hd en
      unfold power2 at a b
      push_cast at b
      linarith only [a,b]

lemma core_energy (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 2 ≤ N → ∀ t : ℕ,
      energy (core 0) N t ≤ D*N*t*(Real.log N)^2 := by
  obtain ⟨A,ha,lossbound⟩ := loss_mass
  refine ⟨576*C+8*A^2,by positivity,?_⟩
  intro N hn t
  have p := log_lower N hn
  have l : 0 ≤ Real.log N := by linarith
  have a : energy raw N t ≤ 32*C*(1+Real.log N)^2*N*t := by
    apply (J_window N N (by omega) le_rfl C hc (from_integral C s) _).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left _ _) (by positivity)
  have pos : ∀ i, 0 ≤ tailLoss 0 i := by
    intro i; unfold tailLoss; split; exact loss_pos _ _; exact le_rfl
  have b : energy (tailLoss 0) N t ≤ t*(A^2*N) := by
    apply (mass_energy N t _ pos).trans
    rw [← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N), ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (sum_nonneg fun i _ => pos _) _ 2
    rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]
    apply le_trans _ (show ∑ i ∈ Ioc 0 N, loss 0 i ≤ A*Real.sqrt N by simpa using lossbound N 0)
    exact sum_le_sum fun i hi => by simp [tailLoss,(mem_Ioc.mp hi).1]
  calc
    _ ≤ ∑ i ∈ range (N+1), (2*win raw N t i ^2 + 2*win (tailLoss 0) N t i ^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [core_eq,mix_win]
      linarith only [sq_nonneg (win raw N t i + win (tailLoss 0) N t i)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      unfold energy at a b
      have p1 := pow_le_pow_left₀ (show 0 ≤ 1+Real.log N by positivity)
        (show 1+Real.log N ≤ 3*Real.log N by linarith) 2
      have p2 := pow_le_pow_left₀ (by norm_num) p 2
      linarith only [a,b,mul_le_mul_of_nonneg_right p1 (show 0 ≤ C*N*t by positivity),
        mul_le_mul_of_nonneg_right p2 (show 0 ≤ A^2*N*t by positivity)]

def kept (N X h i j : ℕ) : Prop :=
  h < |delta X h i * delta X h j| * Real.log N ∧
  h < (delta X h i * Real.log N)^2 ∧ h < (delta X h j * Real.log N)^2 ∧
  |model X h i| < Real.log N * |model X h j| ∧
  |model X h j| < Real.log N * |model X h i|

open Classical in
def picked (N X h i j : ℕ) :=
  if kept N X h i j then model X h i * model X h j else 0

lemma model_le (N X h i : ℕ) (hi : i ≤ N) (hn : 2 ≤ N) :
    |model X h i| ≤ Real.log N * |delta X h i| := by
  unfold model
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases iz : i = 0
  · simp [iz,Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))]
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))]
  exact Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hi)

lemma picked_cost (N X h i j : ℕ) (hn : 2 ≤ N) (hi : i ≤ N) (hj : j ≤ N) :
    Real.log N * |model X h i * model X h j - picked N X h i j| ≤
      h*(Real.log N)^2 + model X h i ^2 + model X h j ^2 := by
  have u := log_lower N hn
  have l : 0 ≤ Real.log N := by linarith
  unfold picked
  split
  next => rw [sub_self,abs_zero,mul_zero]; positivity
  next no =>
    rw [sub_zero,abs_mul]
    unfold kept at no
    simp only [not_and_or,not_lt] at no
    rcases no with a|a|a|a|a
    · rw [abs_mul] at a
      have g := mul_le_mul (model_le N X h i hi hn) (model_le N X h j hj hn) (abs_nonneg _)
        (by positivity)
      linarith only [mul_le_mul_of_nonneg_left g l,mul_le_mul_of_nonneg_left a (sq_nonneg (Real.log N)),
        sq_nonneg (model X h i),sq_nonneg (model X h j)]
    · have b := pow_le_pow_left₀ (abs_nonneg _) (model_le N X h i hi hn) 2
      rw [sq_abs,mul_pow,sq_abs] at b
      have e : model X h i^2 ≤ h := by linarith
      have v := sq_nonneg (Real.log N * |model X h i| - |model X h j|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at v
      linarith only [v,mul_le_mul_of_nonneg_left e (sq_nonneg (Real.log N)),
        sq_nonneg (model X h i),sq_nonneg (model X h j),mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg (Real.log N))]
    · have b := pow_le_pow_left₀ (abs_nonneg _) (model_le N X h j hj hn) 2
      rw [sq_abs,mul_pow,sq_abs] at b
      have e : model X h j^2 ≤ h := by linarith
      have v := sq_nonneg (Real.log N * |model X h j| - |model X h i|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at v
      linarith only [v,mul_le_mul_of_nonneg_left e (sq_nonneg (Real.log N)),
        sq_nonneg (model X h i),sq_nonneg (model X h j),mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg (Real.log N))]
    · linarith only [mul_le_mul_of_nonneg_right a (abs_nonneg (model X h i)),sq_abs (model X h i),
        sq_nonneg (model X h j),mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg (Real.log N))]
    · linarith only [mul_le_mul_of_nonneg_right a (abs_nonneg (model X h j)),sq_abs (model X h j),
        sq_nonneg (model X h i),mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg (Real.log N))]

lemma row_cost (N X h i j : ℕ) (hn : 2 ≤ N) (hi : i ≤ N) (hj : j ≤ N) :
    Real.log N * |keepH (2*X) h i * keepH (2*X) h j - picked N X h i j| ≤
      h*(Real.log N)^2 + 4*(keepH (2*X) h i ^ 2 + keepH (2*X) h j ^ 2) +
      13*(Real.log N)^2*(defect X h i ^ 2 + defect X h j ^ 2) := by
  have u := log_lower N hn
  have l : 0 ≤ Real.log N := by linarith
  have m (a b c d p U V : ℝ) (hu : 1/2 ≤ U) (hp : U*|c*d-p| ≤ V+c^2+d^2) :
      U*|a*b-p| ≤ V+4*(a^2+b^2)+13*U^2*((c-a)^2+(d-b)^2) := by
    have tri : |a*b-p| ≤ |c*d-p| + |a*(d-b)| + |d*(c-a)| := by
      rw [show a*b-p = (c*d-p)-a*(d-b)-d*(c-a) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul,abs_mul] at tri
    have q (x y : ℝ) : 2*U*|x| * |y| ≤ x^2+U^2*y^2 := by
      have e := sq_nonneg (|x|-U*|y|)
      rw [sub_sq,sq_abs,mul_pow,sq_abs] at e
      linarith
    have v := pow_le_pow_left₀ (by norm_num) hu 2
    linarith only [hp,mul_le_mul_of_nonneg_left tri (show 0 ≤ U by linarith),
      q a (d-b),q d (c-a),mul_le_mul_of_nonneg_right v (sq_nonneg (c-a)),
      mul_le_mul_of_nonneg_right v (sq_nonneg (d-b)),sq_nonneg (2*a-c),sq_nonneg (2*b-d),
      sq_nonneg a,sq_nonneg b,sq_nonneg (c-a),sq_nonneg (d-b)]
  exact m _ _ _ _ _ _ _ u (picked_cost N X h i j hn hi hj)

def signed (N X M h : ℕ) := ∑ i ∈ range (M+1), picked N X h i (M-i)
def signedBand (N X h : ℕ) :=
  (11*signed N X N h + 8*signed N X (N-h) h + 2*signed N X (N-2*h) h)/(12*h)

lemma cv_cost (N X M h : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : 2*h ≤ X)
    (hn : 2 ≤ N) (hm : M ≤ N) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    |kp (2*X) M h - signed N X M h| ≤ (2+20000*D)*N*h*Real.log N := by
  have u := log_lower N hn
  have l : 0 < Real.log N := by linarith
  apply le_of_mul_le_mul_left _ l
  unfold kp cv signed
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) l.le).trans
  rw [mul_sum]
  apply (sum_le_sum fun i hi => row_cost N X h i (M-i) hn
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

lemma band_cost (N X h : ℕ) (hx : 2 ≤ X) (hs : N ≤ X^2) (ht : 2*h ≤ X)
    (hn : 2 ≤ N) (hh : 0 < h) (D : ℝ) (hd : 0 ≤ D)
    (en : ∀ s, energy (core 0) N s ≤ D*N*s*(Real.log N)^2) :
    |primeHBand N (2*X) h - signedBand N X h| ≤ 2*(2+20000*D)*N*Real.log N := by
  have b (M : ℕ) (hm : M ≤ N) := abs_le.mp (cv_cost N X M h hx hs ht hn hm D hd en)
  have a := b N le_rfl
  have c := b (N-h) (by omega)
  have e := b (N-2*h) (by omega)
  unfold primeHBand signedBand
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (12:ℝ)*h by positivity),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [a.1,a.2,c.1,c.2,e.1,e.2]

theorem signed_transfer (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L J : ℕ, 2 ≤ N → 0 < L → N ≤ (2^L)^2 →
      L ≤ Nat.clog 2 N → J ≤ L →
      (∑ k ∈ range J, |primeHBand N (cutoffH L) (2^k) - signedBand N (2^L) (2^k)|)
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
      exact band_cost N _ _ (by
        have pp : 0 < 2^k := by positivity
        omega) hs hh hn
        (by positivity) D hd (en N hn)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (2+20000*D)*N*Real.log N by positivity)]

end
end TriangleSharp.BlueCount
#print axioms TriangleSharp.BlueCount.err_abel
#print axioms TriangleSharp.BlueCount.defect_cost
#print axioms TriangleSharp.BlueCount.row_cost
#print axioms TriangleSharp.BlueCount.signed_transfer
