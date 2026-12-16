import RelativeRH
open MeasureTheory Set Chebyshev
namespace GoldbachShortInterval
noncomputable section
set_option maxHeartbeats 600000

theorem cramerIntegrable (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => (Chebyshev.psi y-y)^2) volume a b := by
  convert psi_increment_sq_intervalIntegrable (-1) a b using 1
  funext y
  simp only [add_neg_cancel,zero_mul,psi_zero]
  ring

private theorem scale_iter (F : ℝ → ℝ) (r B : ℝ) (hr : 1 < r)
    (base : ∀ x, 0 ≤ x → x ≤ 1 → F x ≤ B*x^2)
    (step : ∀ x, 0 ≤ x → F x ≤ B*x^2 → F (r*x) ≤ B*(r*x)^2) :
    ∀ x, 0 ≤ x → F x ≤ B*x^2 := by
  have h (n : ℕ) : ∀ x, 0 ≤ x → x ≤ r^n → F x ≤ B*x^2 := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro x hx hx'
      rw [pow_succ] at hx'
      have hr0 : 0 < r := by linarith
      have h0 : 0 ≤ x/r := by positivity
      have hh := step (x/r) h0 (ih _ h0 ((div_le_iff₀ hr0).mpr hx'))
      rw [mul_div_cancel₀ _ hr0.ne'] at hh
      exact hh
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x hr
  exact h n x hx hn.le

private theorem psi_tiny {x y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ x) :
    0 ≤ psi y ∧ psi y ≤ 7*x := by
  refine ⟨psi_nonneg _, (psi_le_const_mul_self hy).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) hy]

private theorem tiny_bound {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hi : IntervalIntegrable f volume 0 x)
    (hf : ∀ y ∈ Icc 0 x, f y ≤ (30*x)^2) :
    (∫ y in (0:ℝ)..x, f y) ≤ 900*x*x^2 := by
  apply (intervalIntegral.integral_mono_on hx hi intervalIntegrable_const hf).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

private abbrev d : ℝ := 1/10000000000000
private abbrev r : ℝ := 1+d
private def inc2 (y : ℝ) := (psi (r*y)-psi y-d*y)^2
private def gap2 (y : ℝ) := (psi y-y)^2
private def cost : ℝ := 15000*d*(Real.log (2.0001/d))^2
private def K : ℝ := 10^25 + 2*cost
private lemma cost0 : 0 ≤ cost := by unfold cost d; positivity
private lemma K0 : 10^25 ≤ K := by unfold K; linarith [cost0]

private theorem rel_global (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 0 ≤ x → (∫ y in (0:ℝ)..x, inc2 y) ≤ K*x^2 := by
  have tiny (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1100000000000000000) :
      (∫ y in (0:ℝ)..x, inc2 y) ≤ K*x^2 := by
    apply le_trans (tiny_bound (f:=inc2) hx (psi_increment_sq_intervalIntegrable d 0 x) ?_)
      (mul_le_mul_of_nonneg_right (by linarith [K0] : 900*x ≤ K) (sq_nonneg x))
    intro y hy
    obtain ⟨h1,h2⟩ := hy
    have a := psi_tiny h1 h2
    have b := psi_tiny (y:=r*y) (x:=2*x) (by unfold r d; positivity)
      (by unfold r d; linarith)
    unfold inc2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 30*x by positivity),abs_le]
    have dd : 0 ≤ d*y ∧ d*y ≤ x := by unfold d; constructor <;> linarith
    constructor <;> linarith only [a.1,a.2,b.1,b.2,dd.1,dd.2,hx]
  apply scale_iter _ 100 K (by norm_num) (fun x hx hu => tiny x hx (by linarith))
  intro x hx ih
  by_cases h : 1100000000000000000 ≤ 100*x
  · have b := RH_relative_moment hRH h (δ:=d) (by unfold d; norm_num) le_rfl (by unfold d; linarith)
    rw [show 100*x/100=x by ring] at b
    have c : (∫ y in x..100*x, inc2 y) ≤ cost*(100*x)^2 := b.trans_eq (by unfold cost; ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable inc2 volume 0 x from psi_increment_sq_intervalIntegrable d _ _)
      (show IntervalIntegrable inc2 volume x (100*x) from psi_increment_sq_intervalIntegrable d _ _)]
    apply (add_le_add ih c).trans
    unfold K
    linarith [mul_nonneg cost0 (sq_nonneg x),sq_nonneg x]
  · exact tiny _ (by positivity) (by linarith)


private theorem sq_step (y : ℝ) :
    gap2 (r*y) ≤ (1+d/2)*gap2 y + 20000000000001*inc2 y := by
  have h : psi (r*y)-r*y = (psi y-y) + (psi (r*y)-psi y-d*y) := by unfold r; ring
  unfold gap2 inc2
  rw [h]
  have q : ∀ a b : ℝ, (a+b)^2 ≤ (1+d/2)*a^2+20000000000001*b^2 := by
    intro a b
    unfold d
    linarith only [sq_nonneg (a-20000000000000*b)]
  exact q _ _

theorem RH_cramer (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (∫ y in (0:ℝ)..x, (Chebyshev.psi y-y)^2) ≤ C*x^2 := by
  let C := 10^27 * K
  have c0 : 900 ≤ C := by unfold C; linarith [K0]
  have hr : 1 < r := by unfold r d; norm_num
  have hr0 : 0 < r := by linarith
  refine ⟨C,by linarith,?_⟩
  apply scale_iter (fun x => ∫ y in (0:ℝ)..x, gap2 y) r C hr
  · intro x hx hu
    apply le_trans (tiny_bound (f:=gap2) hx (cramerIntegrable 0 x) ?_)
      (mul_le_mul_of_nonneg_right (by linarith : 900*x ≤ C) (sq_nonneg x))
    intro y hy
    have a := psi_tiny hy.1 hy.2
    unfold gap2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 30*x by positivity),abs_le]
    constructor <;> linarith [hy.1,hy.2]
  intro x hx ih
  have i : IntervalIntegrable (fun y => gap2 (r*y)) volume 0 x := by
    have h := (cramerIntegrable 0 (r*x)).comp_mul_left (c:=r)
    rw [zero_div,mul_div_cancel_left₀ _ hr0.ne'] at h
    exact h
  have j : IntervalIntegrable gap2 volume 0 x := cramerIntegrable 0 x
  have k : IntervalIntegrable inc2 volume 0 x := psi_increment_sq_intervalIntegrable d 0 x
  have ji := j.const_mul (1+d/2)
  have ki := k.const_mul 20000000000001
  have h := intervalIntegral.integral_mono_on hx i (ji.add ki) (fun y _ => sq_step y)
  rw [intervalIntegral.integral_add ji ki, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have eq := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=x) gap2 r
  rw [smul_eq_mul,mul_zero] at eq
  rw [← eq]
  apply (mul_le_mul_of_nonneg_left (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left ih (by unfold d; positivity))
    (mul_le_mul_of_nonneg_left (rel_global hRH x hx) (by norm_num)))) hr0.le).trans
  unfold C r d
  linarith only [mul_nonneg (show 0 ≤ K by linarith [K0]) (sq_nonneg x)]

#print axioms RH_cramer

private lemma cramer_cell (i : ℕ) :
    (psi i-(i:ℝ))^2 ≤ 2*(∫ y in (i:ℝ)..(i+1:ℝ), gap2 y)+2 := by
  have hi : IntervalIntegrable gap2 volume i (i+1:ℝ) := cramerIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) volume i (i+1:ℝ) := intervalIntegrable_const
  have h : (∫ _y in (i:ℝ)..(i+1:ℝ), (psi i-(i:ℝ))^2) ≤
      ∫ y in (i:ℝ)..(i+1:ℝ), 2*gap2 y + 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      ((hi.const_mul 2).add hc)
    intro y hy
    obtain ⟨a,b⟩ := hy
    have p : psi y = psi i := by
      rw [psi_eq_psi_coe_floor y, (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans a.le : 0 ≤ y)).mpr ⟨a.le,b⟩]
    unfold gap2
    rw [p]
    have s : (y-i)^2 ≤ 1 := by nlinarith
    linarith only [sq_nonneg (psi i-y-(y-i)),s]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hi.const_mul 2) hc,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,smul_eq_mul] at h
  linarith

theorem RH_discrete_cramer (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∑ i ∈ Finset.range m, (Chebyshev.psi (i:ℝ)-(i:ℝ))^2) ≤ C*m^2 := by
  obtain ⟨C,hc,g⟩ := RH_cramer hRH
  refine ⟨2*C+2,by positivity,?_⟩
  have h (m : ℕ) : (∑ i ∈ Finset.range m, (psi (i:ℝ)-(i:ℝ))^2) ≤
      2*(∫ y in (0:ℝ)..(m:ℝ), gap2 y)+2*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals
        (show IntervalIntegrable gap2 volume 0 m from cramerIntegrable 0 m)
        (show IntervalIntegrable gap2 volume m (m+1:ℝ) from cramerIntegrable _ _)]
      linarith [cramer_cell m]
  intro m
  have s : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) m)
  have t : (∫ y in (0:ℝ)..(m:ℝ), gap2 y) ≤ C*m^2 := g _ (by positivity)
  linarith [h m]

end
end GoldbachShortInterval
#print axioms GoldbachShortInterval.cramerIntegrable
#print axioms GoldbachShortInterval.RH_discrete_cramer
