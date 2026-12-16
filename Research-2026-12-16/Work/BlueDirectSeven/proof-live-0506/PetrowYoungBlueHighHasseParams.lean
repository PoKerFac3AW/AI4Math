import PetrowYoungBlueHighHasseCount
open Finset Polynomial
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1300000
theorem params {r m s L:ℕ} (hm:2≤m) (hs:16*(2*r+1)*m^2≤s) (he:s^2=m*L+1):
    ∃B D:ℕ,0<L ∧ D≤s^2 ∧ D*(L+B+2*r*D)<L*B*m ∧
      ∀ N:ℕ,N*D≤L+s^2*B+r*s^2 → m*N≤s^2+((r*m+2)*32*(2*r+1)*m)*s:=by
  let k:=2*r+1
  let C:=8*k*m^2
  let B:=s/C
  let U:=m*B
  let D:=U-1
  have kp:0<k:=by dsimp [k];omega
  have cm:0<C:=by dsimp [C];positivity
  have bpos:0<B:=Nat.div_pos (by dsimp [C,k];nlinarith only [hs,Nat.zero_le ((2*r+1)*m^2)]) cm
  have low:C*B≤s:=by simpa only [B,Nat.mul_comm] using Nat.div_mul_le_self s C
  have high:s<(B+1)*C:=(Nat.div_lt_iff_lt_mul cm).mp (Nat.lt_succ_self B)
  have u0:2≤U:=by dsimp [U];nlinarith only [Nat.mul_le_mul hm bpos]
  have dpos:0<D:=by dsimp [D];omega
  have du:D+1=U:=by dsimp [D];omega
  have Bu:B≤U:=by dsimp [U];exact Nat.le_mul_of_pos_left _ (by omega)
  have cmB:C*B=8*k*m*U:=by dsimp [C,U];ring
  have lU:8*k*m*U≤s:=cmB ▸ low
  have sU:s≤16*k*m*U:=by
    calc
      _ ≤ (B+1)*C:=high.le
      _ ≤ (2*B)*C:=Nat.mul_le_mul_right _ (by omega)
      _ = _:=by dsimp [C,U];ring
  have sD:s≤32*k*m*D:=sU.trans (by
    have hd:=Nat.mul_le_mul_left (16*k*m) (show U≤2*D by omega);nlinarith only [hd])
  have km:0<k*m:=Nat.mul_pos kp (by omega)
  have big:k*U^2<L:=by
    have hh:=Nat.pow_le_pow_left lU 2
    have ha:k*m*U^2≤(k*m*U)^2:=by
      have h:=Nat.le_mul_of_pos_left (k*m*U^2) km;nlinarith only [h]
    have hb:1≤(k*m*U)^2:=Nat.one_le_pow _ _ (Nat.mul_pos km (by omega))
    by_contra! e
    have h':=Nat.mul_le_mul_left m e
    nlinarith only [he,hh,ha,hb,h']
  have dim:D*(L+B+2*r*D)<L*B*m:=by
    have hh:D*(B+2*r*D)≤k*U^2:=by
      calc
        _ ≤ U*(U+2*r*U):=Nat.mul_le_mul (by omega) (Nat.add_le_add Bu (Nat.mul_le_mul_left _ (by omega)))
        _ = _:=by dsimp [k];ring
    have ee:L*B*m=D*L+L:=by rw [show L*B*m=L*U by dsimp [U];ring,←du];ring
    rw [ee];nlinarith only [hh,big]
  refine ⟨B,D,by omega,?_,dim,?_⟩
  · have h:U≤s:=by have g:=Nat.le_mul_of_pos_left U (show 0<8*k*m by positivity);exact g.trans lU
    exact (show D≤s by omega).trans (Nat.le_self_pow (by decide) _)
  · intro N hn
    apply (fun h:m*N*D≤(s^2+((r*m+2)*32*k*m)*s)*D=>Nat.le_of_mul_le_mul_right h dpos)
    have h':=Nat.mul_le_mul_left m hn
    have bQ:L*m≤s^2:=by nlinarith only [he]
    have E:(r*m+2)*s^2≤((r*m+2)*32*k*m)*s*D:=by
      calc
        _ = (r*m+2)*s*s:=by ring
        _ ≤ (r*m+2)*s*(32*k*m*D):=Nat.mul_le_mul_left _ sD
        _ = _:=by ring
    have hq:=congrArg (fun u:ℕ=>s^2*u) (show m*B=D+1 from du.symm)
    change s^2*(m*B)=s^2*(D+1) at hq
    nlinarith only [h',bQ,E,hq]
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.params