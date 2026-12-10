import PetrowYoungBlueStepanovCount
open Finset Polynomial
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1100000
/-- Numerical parameter choice. No constants depend on the extension size;
the polynomial loss in the fixed character order is discarded by the power
method, not placed in the Burgess bound. -/
theorem parameters {m s L:ℕ} (hm:2≤m) (hs:16*m^2≤s) (he:s^2=m*L+1):
    ∃ B D:ℕ,0<L ∧ D≤s^2 ∧ D*(L+B+3*D)<L*B*m ∧
      ∀ N:ℕ,N*D≤L+s^2*B+2*s^2 → m*N≤s^2+128*m^3*s:=by
  let C:=8*m^2
  let B:=s/C
  let U:=m*B
  let D:=U-1
  have cm:0<C:=by dsimp [C];positivity
  have bpos:0<B:=Nat.div_pos (by dsimp [C];omega) cm
  have low:C*B≤s:=by simpa only [B,Nat.mul_comm] using Nat.div_mul_le_self s C
  have high:s<(B+1)*C:=(Nat.div_lt_iff_lt_mul cm).mp (Nat.lt_succ_self B)
  have u0:2≤U:=by dsimp [U];nlinarith only [Nat.mul_le_mul hm bpos]
  have dpos:0<D:=by dsimp [D];omega
  have du:D+1=U:=by dsimp [D];omega
  have Bu:B≤U:=by dsimp [U];exact Nat.le_mul_of_pos_left _ (by omega)
  have mc:C*B=8*m*U:=by dsimp [C,U];ring
  have lU:8*m*U≤s:=mc ▸ low
  have sU:s≤16*m*U:=by
    calc
      _ ≤ (B+1)*C:=high.le
      _ ≤ (2*B)*C:=Nat.mul_le_mul_right _ (by omega)
      _ = _:=by dsimp [C,U];ring
  have sD:s≤32*m*D:=sU.trans (by
    have :=Nat.mul_le_mul_left (16*m) (show U≤2*D by omega);nlinarith only [this])
  have mU:1≤m*U:=Nat.mul_pos (by omega) (by omega)
  have big:4*U^2<L:=by
    have hh:=Nat.pow_le_pow_left lU 2
    have t:m*U^2≤(m*U)^2:=by
      have :=Nat.le_mul_of_pos_left (m*U^2) (by omega:0<m)
      nlinarith only [this]
    have t':1≤(m*U)^2:=Nat.one_le_pow _ _ mU
    by_contra! h
    have hl:=Nat.mul_le_mul_left m h
    nlinarith only [he,hh,t,t',hl]
  have dim:D*(L+B+3*D)<L*B*m:=by
    have hh:D*(B+3*D)≤4*U^2:=by
      calc
        _ ≤ U*(U+3*U):=Nat.mul_le_mul (by omega) (by omega)
        _ = _:=by ring
    have ee:L*B*m=D*L+L:=by rw [show L*B*m=L*U by dsimp [U];ring,←du];ring
    rw [ee];nlinarith only [hh,big]
  refine ⟨B,D,by omega,?_,dim,?_⟩
  · have h:U≤s:=by
      have g:=Nat.le_mul_of_pos_left U (by omega:0<8*m);exact g.trans lU
    exact (show D≤s by omega).trans (Nat.le_self_pow (by decide) _)
  · intro N hn
    apply (fun h:m*N*D≤(s^2+128*m^3*s)*D=>Nat.le_of_mul_le_mul_right h dpos)
    have h':=Nat.mul_le_mul_left m hn
    have bQ:L*m≤s^2:=by nlinarith only [he]
    have E:(2*m+2)*s^2≤128*m^3*s*D:=by
      calc
        _ = (2*m+2)*s*s:=by ring
        _ ≤ (2*m+2)*s*(32*m*D):=Nat.mul_le_mul_left _ sD
        _ ≤ _:=by
          have hm2:m≤m^2:=Nat.le_self_pow (by decide) _
          have hm3:m^2≤m^3:=Nat.pow_le_pow_right (by omega) (by decide)
          have hh:64*m^2+64*m≤128*m^3:=by omega
          nlinarith only [Nat.mul_le_mul_right (s*D) hh]
    have ee:m*B=D+1:=du.symm
    have hq:=congrArg (fun u:ℕ=>s^2*u) ee
    change s^2*(m*B)=s^2*(D+1) at hq
    nlinarith only [h',bQ,E,hq]
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.parameters