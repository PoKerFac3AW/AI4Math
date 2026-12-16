import PetrowYoungBlueOddPowerAverage
import PetrowYoungBlueGeneralEdges
import PetrowYoungBlueInduced
open Finset PetrowYoungParameters PetrowYoungInterval PetrowYoungOptimize PetrowYoungComposite PetrowYoungGeneral PetrowYoungAverage
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
theorem odd_burgess {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (p k:ℕ) (hp:p.Prime) (hk:0<k) [NeZero (p^(2*k+1))] (χ:DirichletCharacter ℂ (p^(2*k+1))),χ.IsPrimitive →
    ∀ (H:ℕ) (N:ZMod (p^(2*k+1))),‖win χ N H‖≤C*(H:ℝ)^(1/2:ℝ)*((p^(2*k+1):ℕ):ℝ)^(3/16+ε):=by
  obtain ⟨K,hK,havg⟩:=odd_average hε
  let C:=max 64 (max (1+ε⁻¹) (2*K))
  have c64:64≤C:=le_max_left ..
  have cl:1+ε⁻¹≤C:=(le_max_left ..).trans (le_max_right ..)
  have ck:2*K≤C:=(le_max_right ..).trans (le_max_right ..)
  have c0:0<C:=lt_of_lt_of_le (by norm_num:0<(64:ℝ)) c64
  refine ⟨C,c0,?_⟩
  intro p k hp hk _ χ hc H
  let q:=p^(2*k+1)
  have q1:1<q:=by dsimp [q];exact Nat.one_lt_pow (by omega) hp.one_lt
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro N
    by_cases small:H<64*Blen q 4
    · exact (smallQ χ N hε small).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c64 (by positivity)) (by positivity))
    by_cases large:(q:ℝ)^(5/8:ℝ)≤H
    · exact (longQ q1 χ hc N hε large).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cl (by positivity)) (by positivity))
    let B:=Blen q 4
    let A:=H/(64*B)
    let U:=unitsU p A
    let T:=U×ˢ(univ:Finset (Fin B))
    let shiftF (t:ℕ×Fin B):=t.1*t.2.val
    have hlo:=le_of_not_gt small
    have hhi:=(lt_of_not_ge large).le
    obtain ⟨b1,_,_,_⟩:=B_props (p:=q) q1.le (by decide:1≤4)
    obtain ⟨_,_,hab,_,hu⟩:=paramsQ hp q1.le hlo hhi
    have H0:0<H:=by change 64*B≤H at hlo;change 1≤B at b1;omega
    have up:(0:ℝ)<U.card:=by
      have ub:0<U.card:=by
        change H≤256*B*U.card at hu
        by_contra! e;rw [Nat.eq_zero_of_le_zero e,mul_zero] at hu;omega
      exact_mod_cast ub
    have wp:(0:ℝ)<(U.card:ℝ)*B:=mul_pos up (by exact_mod_cast b1)
    have hka t (ht:t∈T):shiftF t≤A*B:=Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp (mem_product.mp ht).1).1).2 t.2.isLt.le
    let M:=C*((H:ℝ)^(1/2:ℝ)/4)*(q:ℝ)^(3/16+ε)
    have hind n (hn:n≤A*B) (x:ZMod q):‖win χ x n‖≤M:=by
      have hn':64*(A*B)≤H:=hab
      have hlen:n<H:=by omega
      have hh:16*(n:ℝ)≤H:=by exact_mod_cast (show 16*n≤H by omega)
      have hsq:=Real.sqrt_le_sqrt hh
      rw [Real.sqrt_mul (by norm_num:0≤(16:ℝ)),show Real.sqrt (16:ℝ)=4 by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(4:ℝ))],Real.sqrt_eq_rpow,Real.sqrt_eq_rpow] at hsq
      exact (ih n hlen x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)^(1/2:ℝ)≤(H:ℝ)^(1/2:ℝ)/4) c0.le) (by positivity))
    have hm:=average_shifts T shiftF χ N H (A*B) hind hka
    have tc:(T.card:ℝ)=(U.card:ℝ)*B:=by simp [T]
    rw [tc] at hm
    change (U.card:ℝ)*B*‖win χ N H‖≤‖avg χ N U B H‖+(U.card:ℝ)*B*(2*M) at hm
    have hh:=havg p k H hp hk χ hc N hlo hhi
    apply (mul_le_mul_iff_right₀ wp).mp
    apply hm.trans ((add_le_add_left hh _).trans ?_)
    rw [←mul_add];apply mul_le_mul_of_nonneg_left _ wp.le
    have hk:=mul_le_mul_of_nonneg_right ck (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) (1/2:ℝ)) (Real.rpow_nonneg (Nat.cast_nonneg q) (3/16+ε)))
    dsimp only [M];linarith only [hk]

theorem odd_induced {ε:ℝ} (hε:0<ε) : ∃ C:ℝ,0<C ∧
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 →
    (∃ p k:ℕ,p.Prime ∧ 0<k ∧ χ.conductor=p^(2*k+1)) → ∀ N H:ℕ,
    ‖∑ k∈Ioc N (N+H),χ k‖≤C*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε):=by
  apply PetrowYoungConductorFamily.transfer_family (a:=1/2) (b:=3/16) (by norm_num) (by norm_num)
    (fun q=>∃ p k:ℕ,p.Prime ∧ 0<k ∧ q=p^(2*k+1)) _ hε
  intro η hη
  obtain ⟨C,hC,h⟩:=odd_burgess hη
  refine ⟨C,hC,?_⟩
  intro q _ χ hq hc hn he N H _
  obtain ⟨p,k,hp,hk,rfl⟩:=he
  have hh:=h p k hp hk χ hc H ((N+1:ℕ):ZMod (p^(2*k+1)))
  have eq:Finset.Ioc N (N+H)=Finset.Ico (N+1) (N+H+1):=by ext n;simp only [mem_Ioc,mem_Ico];omega
  rw [eq,sum_Ico_eq_sum_range,show N+H+1-(N+1)=H by omega]
  simpa only [win,Nat.cast_add,Nat.cast_one] using hh
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.odd_burgess
#print axioms PetrowYoungCoalesced.odd_induced