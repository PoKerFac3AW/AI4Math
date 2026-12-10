import PetrowYoungBlueGeneralAmplify
open Finset PetrowYoungParameters PetrowYoungInterval
open scoped Classical
namespace PetrowYoungGeneral
noncomputable section
set_option maxHeartbeats 700000
theorem smallQ {q H:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N:ZMod q)
    {ε:ℝ} (hε:0<ε) (h:H<64*Blen q 4):‖win χ N H‖≤64*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε):=by
  have q1:(1:ℝ)≤q:=by exact_mod_cast NeZero.pos q
  have h0:(0:ℝ)<q:=zero_lt_one.trans_le q1
  have b:((Blen q 4:ℕ):ℝ)≤(q:ℝ)^(1/4:ℝ):=by unfold Blen;apply Nat.floor_le;positivity
  have hH:(H:ℝ)≤64*(q:ℝ)^(1/4:ℝ):=(show (H:ℝ)≤64*(Blen q 4:ℝ) by exact_mod_cast h.le).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  have ht:=Real.rpow_le_rpow (Nat.cast_nonneg H) hH (by norm_num:0≤(1/2:ℝ))
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h0.le _),←Real.rpow_mul h0.le,show (1/4:ℝ)*(1/2)=1/8 by norm_num] at ht
  have h64:(64:ℝ)^(1/2:ℝ)=8:=by rw [←Real.sqrt_eq_rpow,show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(8:ℝ))]
  rw [h64] at ht
  have hqy:=(Real.rpow_le_rpow_of_exponent_le q1 (show (1/8:ℝ)≤3/16+ε by linarith))
  have htriv:‖win χ N H‖≤H:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈range H,(1:ℝ):=sum_le_sum (fun i _=>χ.norm_le_one _)
      _ = _ :=by simp
  apply htriv.trans
  have hh:((H:ℝ)^(1/2:ℝ))^2=H:=by rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hx:=(mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hqy (by norm_num))) (Real.rpow_nonneg (Nat.cast_nonneg H) (1/2:ℝ)))
  nlinarith only [hx,hh,mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) (1/2:ℝ)) (Real.rpow_nonneg h0.le (3/16+ε))]

theorem longQ {q H:ℕ} [NeZero q] (hq:1<q) (χ:DirichletCharacter ℂ q) (hc:χ.IsPrimitive) (N:ZMod q)
    {ε:ℝ} (hε:0<ε) (hh:(q:ℝ)^(5/8:ℝ)≤H):
    ‖win χ N H‖≤(1+ε⁻¹)*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε):=by
  have q1:(1:ℝ)≤q:=by exact_mod_cast NeZero.pos q
  have q0:=zero_lt_one.trans_le q1
  have hd:=Real.rpow_le_rpow (Real.rpow_nonneg q0.le _) hh (by norm_num:0≤(1/2:ℝ))
  rw [←Real.rpow_mul q0.le,show (5/8:ℝ)*(1/2)=5/16 by norm_num] at hd
  have hlog:1+Real.log (q:ℝ)≤(1+ε⁻¹)*(q:ℝ)^ε:=by
    have h:=Real.log_natCast_le_rpow_div q hε
    have h1:=Real.one_le_rpow q1 hε.le
    rw [add_mul,one_mul];rw [div_eq_inv_mul] at h;linarith
  apply (PetrowYoungPV.primitive_polya_vinogradov hq χ hc N H).trans
  calc
    _ ≤ Real.sqrt (q:ℝ)*((1+ε⁻¹)*(q:ℝ)^ε):=mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = (1+ε⁻¹)*(q:ℝ)^(5/16:ℝ)*(q:ℝ)^(3/16+ε):=by
      rw [Real.sqrt_eq_rpow,mul_assoc (1+ε⁻¹),←Real.rpow_add q0,show (5/16:ℝ)+(3/16+ε)=1/2+ε by ring,Real.rpow_add q0];ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
end
end PetrowYoungGeneral
#print axioms PetrowYoungGeneral.longQ