import PetrowYoungBlueGeneralAmplify
open Finset PetrowYoungParameters PetrowYoungInterval PetrowYoungOptimize PetrowYoungComposite
open scoped Classical
namespace PetrowYoungGeneral
noncomputable section
set_option maxHeartbeats 780000
theorem paramsQ {p q H:ℕ} (hp:p.Prime) (hq:1≤q)
    (hlo:64*Blen q 4≤H) (hhi:(H:ℝ)≤(q:ℝ)^(5/8:ℝ)) :
    let B:=Blen q 4
    let A:=H/(64*B)
    1≤A ∧ A≤H ∧ 64*(A*B)≤H ∧ A*H≤q ∧ H≤256*B*(unitsU p A).card := by
  dsimp only
  let B:=Blen q 4
  let A:=H/(64*B)
  obtain ⟨hB,_,_,hB'⟩:=B_props (p:=q) hq (by decide:1≤4)
  have hq0:(0:ℝ)<q:=by exact_mod_cast (show 0<q by omega)
  have dpos:0<64*B:=by dsimp [B];positivity
  have ha:1≤A:=Nat.div_pos hlo dpos
  have hmul:(64*B)*A≤H:=Nat.mul_div_le _ _
  refine ⟨ha,Nat.div_le_self ..,by simpa only [mul_assoc,mul_left_comm,mul_comm] using hmul,?_,?_⟩
  · have hh:=pow_le_pow_left₀ (Nat.cast_nonneg H:(0:ℝ)≤_) hhi 2
    have eq:((q:ℝ)^(5/8:ℝ))^2=(q:ℝ)*(q:ℝ)^(1/4:ℝ):=by
      rw [←Real.rpow_two,←Real.rpow_mul hq0.le,show (5/8:ℝ)*2=1+1/4 by norm_num,Real.rpow_add hq0,Real.rpow_one]
    rw [eq] at hh
    have bf:(q:ℝ)^(1/4:ℝ)≤2*(B:ℝ):=by simpa using hB'
    have ht:=hh.trans (mul_le_mul_of_nonneg_left bf hq0.le)
    have hm:64*(B:ℝ)*A≤H:=by exact_mod_cast hmul
    have hb:(0:ℝ)<B:=by exact_mod_cast hB
    have he:(A:ℝ)*H≤q:=by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<64*B by positivity)).mp
      calc
        _ = (64*(B:ℝ)*A)*H:=by ring
        _ ≤ (H:ℝ)^2:=by rw [sq];gcongr
        _ ≤ _:=ht.trans (by nlinarith [mul_nonneg hq0.le hb.le])
    exact_mod_cast he
  · have ht:H<(A+1)*(64*B):=(Nat.div_lt_iff_lt_mul dpos).mp (Nat.lt_succ_self A)
    have hh:=units_lower (A:=A) hp
    exact (ht.le.trans (Nat.mul_le_mul_right _ (show A+1≤2*A by omega))).trans (by nlinarith [Nat.mul_le_mul_left (128*B) hh])

theorem cube_moment_box {p:ℕ} (hp:p.Prime):Blen (p^3) 4≤p:=by
  have h:= (B_props (p:=p^3) (Nat.one_le_pow _ _ hp.one_le) (by decide:1≤4)).2.2.1
  have h':(Blen (p^3) 4)^4≤p^3:=by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_left (by decide:4≠0)).1 (h'.trans (Nat.pow_le_pow_right hp.pos (by decide:3≤4)))
end
end PetrowYoungGeneral
#print axioms PetrowYoungGeneral.paramsQ