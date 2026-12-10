import PetrowYoungBlueInduced
import PetrowYoungBlueLValue
open Finset PetrowYoungConductorFamily PetrowYoungLValue
open Set MeasureTheory Complex
open scoped Classical Topology
namespace PetrowYoungCentral
noncomputable section
set_option maxHeartbeats 900000
/-- Pass a power-saving estimate for unweighted character sums to a quantitative
central-value estimate. This is direct Mellin integration, with the actual
integral constant 1/δ; no analytic-subconvexity assumption. -/
theorem central_of_sum {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hn:χ≠1)
    {δ M:ℝ} (hδ:0<δ) (hδ':δ≤1/2) (hM:0≤M)
    (hh:∀ n:ℕ, ‖charPartialSum χ n‖≤ M*(n:ℝ)^(1/2-δ)) (t:ℝ) :
    ‖χ.LFunction ((1:ℂ)/2+Complex.I*(t:ℂ))‖ ≤ (1+|t|)*(M/δ) := by
  let s:ℂ := (1:ℂ)/2+Complex.I*(t:ℂ)
  have hs : s.re=1/2 := by norm_num [s,Complex.add_re,Complex.mul_re]
  have hs0 : 0<s.re := by rw [hs];norm_num
  have ht : ‖s‖≤1+|t| := by
    calc
      _ ≤ ‖(1:ℂ)/2‖+‖Complex.I*(t:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_div,norm_mul];norm_num [Real.norm_eq_abs]
  have e : -1-δ < -1 := by linarith
  have Intg : IntegrableOn (fun x:ℝ=>M*x^(-1-δ)) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt e zero_lt_one).const_mul M
  have hm0 : ∀ x∈Ioi (1:ℝ), ‖(x:ℂ)^(-s-1)*charPartialSum χ ⌊x⌋₊‖ ≤ M*x^(-1-δ) := by
    intro x hx
    have hx0 := zero_lt_one.trans (mem_Ioi.mp hx)
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.neg_re,Complex.one_re,hs]
    have hx' := Real.rpow_le_rpow (Nat.cast_nonneg ⌊x⌋₊) (Nat.floor_le hx0.le) (by linarith:0≤1/2-δ)
    calc
      _ ≤ x^(-(1/2:ℝ)-1)*(M*x^(1/2-δ)) :=
        mul_le_mul_of_nonneg_left ((hh _).trans (mul_le_mul_of_nonneg_left hx' hM)) (by positivity)
      _ = M*x^(-1-δ) := by
        rw [mul_left_comm,←Real.rpow_add hx0];congr 2;ring
  have hbound := norm_integral_le_of_norm_le Intg ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hm0))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt e zero_lt_one,Real.one_rpow,show (-1-δ)+1= -δ by ring] at hbound
  change ‖χ.LFunction s‖≤_
  rw [LFunction_eq_remainderMellin χ hn hs0,remainderMellin_eq_integral]
  simp only [charMean_eq,if_neg hn,mul_zero,sub_zero,norm_mul]
  apply mul_le_mul ht _ (norm_nonneg _) (by positivity)
  convert hbound using 1 <;> ring

lemma sum_atZero {q:ℕ} (χ:DirichletCharacter ℂ q) (n:ℕ) :
    (∑ k∈Finset.Ioc 0 n,χ (k:ZMod q))=charPartialSum χ n := by
  have h : Finset.Ioc 0 n=Finset.Ico 1 (n+1) := by ext a;simp only [Finset.mem_Ico,Finset.mem_Ioc];omega
  rw [h,sum_Ico_eq_sum_range]
  simp [charPartialSum,add_comm]

/-- For primitive conductors m² with m squarefree, the Burgess bound implies
a genuine q-aspect 3/16 subconvex estimate at the center, including the
explicit non-uniform-in-t factor 1+|t|. This is *not* the full Weyl 1/6 bound. -/
theorem conductor_subconvex (ε:ℝ) (hε:0<ε) :
    ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q), χ≠1 →
    (∃ m:ℕ,1<m ∧ Squarefree m ∧ χ.conductor=m^2) → ∀ t:ℝ,
    ‖χ.LFunction ((1:ℂ)/2+Complex.I*(t:ℂ))‖ ≤ K*(1+|t|)*(q:ℝ)^(3/16+ε) := by
  let η:=ε/2
  let δ:=min η (1/4)
  have he:0<η := by dsimp [η];positivity
  have hd:0<δ := lt_min he (by norm_num)
  have hdu : δ≤η := min_le_left .. 
  have hhalf : δ≤1/2 := (min_le_right ..).trans (by norm_num : (1/4:ℝ)≤1/2)
  obtain ⟨C,hC,hh⟩ := induced_burgess (r:=2) (by norm_num) he
  refine ⟨C/δ,div_pos hC hd,?_⟩
  intro q _ χ hn hc t
  have q1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have q0 := zero_lt_one.trans_le q1
  have hsum (n:ℕ) : ‖charPartialSum χ n‖ ≤ (C*(q:ℝ)^(3/16+ε))*(n:ℝ)^(1/2-δ) := by
    let u:= n%q
    have hper := (integerRemainder_periodic χ).map_mod_nat n
    have eq : charPartialSum χ u=charPartialSum χ n := by
      simpa only [integerRemainder,charMean_eq,if_neg hn,mul_zero,sub_zero,u] using hper
    have hx:=hh q χ hn hc 0 u
    rw [Nat.zero_add,sum_atZero,eq] at hx
    norm_num at hx
    have hu : (u:ℝ)≤n := by exact_mod_cast Nat.mod_le n q
    have huq : (u:ℝ)≤q := by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le
    have hp : (u:ℝ)^(1/2:ℝ)≤(n:ℝ)^(1/2-δ)*(q:ℝ)^δ := by
      by_cases hz:u=0
      · simp [hz];positivity
      have hu0:(0:ℝ)<u := by exact_mod_cast Nat.pos_of_ne_zero hz
      rw [show (u:ℝ)^(1/2:ℝ)=(u:ℝ)^(1/2-δ)*(u:ℝ)^δ by rw [←Real.rpow_add hu0];congr 1;ring]
      exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hu (by linarith))
        (Real.rpow_le_rpow (Nat.cast_nonneg _) huq hd.le) (by positivity) (by positivity)
    have hQQ : (q:ℝ)^δ*(q:ℝ)^(3/16+η)≤(q:ℝ)^(3/16+ε) := by
      rw [←Real.rpow_add q0];apply Real.rpow_le_rpow_of_exponent_le q1
      dsimp [η] at hdu ⊢;linarith
    apply hx.trans
    calc
      _ ≤ C*((n:ℝ)^(1/2-δ)*(q:ℝ)^δ)*(q:ℝ)^(3/16+η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (by positivity)
      _ = (C*(n:ℝ)^(1/2-δ))*((q:ℝ)^δ*(q:ℝ)^(3/16+η)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hQQ (by positivity)).trans_eq (by ring)
  have hg:=central_of_sum χ hn hd hhalf (by positivity) hsum t
  exact hg.trans_eq (by ring)
end
end PetrowYoungCentral
#print axioms PetrowYoungCentral.conductor_subconvex
