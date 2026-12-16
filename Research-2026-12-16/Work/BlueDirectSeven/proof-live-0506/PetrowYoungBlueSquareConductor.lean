import PetrowYoungBlueAllFamily
import PetrowYoungBlueCentral
open Finset PetrowYoungConductorFamily PetrowYoungAllSquare PetrowYoungInterval PetrowYoungCentral
open PetrowYoungBlue PetrowYoungOptimize DirichletCharacter
open scoped Classical
open Finset PetrowYoungConductorFamily PetrowYoungLValue
open Set MeasureTheory Complex
open scoped Classical Topology

namespace PetrowYoungAllSquare
noncomputable section
set_option maxHeartbeats 700000
theorem square_induced {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 →
      (∃ m:ℕ,1<m ∧ χ.conductor=m^2) → ∀ N H:ℕ,
      ‖∑ k∈Ioc N (N+H),χ k‖≤C*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε) := by
  apply transfer_family (a:=1/2) (b:=3/16) (by norm_num) (by norm_num)
    (fun q=>∃ m:ℕ,1<m ∧ q=m^2) _ hε
  intro η hη
  obtain ⟨C,hC,h⟩:=square_burgess hη
  refine ⟨C,hC,?_⟩
  intro q _ χ hq hc hn hf N H _
  rcases hf with ⟨m,hm,rfl⟩
  letI : NeZero m:=⟨by omega⟩
  have ht:=h m hm χ hc H ((N+1:ℕ):ZMod (m^2))
  have eq:Finset.Ioc N (N+H)=Finset.Ico (N+1) (N+H+1):=by ext n;simp only [Finset.mem_Ioc,Finset.mem_Ico];omega
  rw [eq,sum_Ico_eq_sum_range,show N+H+1-(N+1)=H by omega]
  simpa only [win,Nat.cast_add,Nat.cast_one] using ht
theorem square_subconvex (ε:ℝ) (hε:0<ε) :
    ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q), χ≠1 →
    (∃ m:ℕ,1<m ∧ χ.conductor=m^2) → ∀ t:ℝ,
    ‖χ.LFunction ((1:ℂ)/2+Complex.I*(t:ℂ))‖ ≤ K*(1+|t|)*(q:ℝ)^(3/16+ε) := by
  let η:=ε/2
  let δ:=min η (1/4)
  have he:0<η := by dsimp [η];positivity
  have hd:0<δ := lt_min he (by norm_num)
  have hdu : δ≤η := min_le_left .. 
  have hhalf : δ≤1/2 := (min_le_right ..).trans (by norm_num : (1/4:ℝ)≤1/2)
  obtain ⟨C,hC,hh⟩ := square_induced he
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
end PetrowYoungAllSquare
#print axioms PetrowYoungAllSquare.square_subconvex
