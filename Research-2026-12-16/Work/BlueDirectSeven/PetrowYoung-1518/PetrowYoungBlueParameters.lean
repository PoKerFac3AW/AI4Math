import PetrowYoungBlueCollision
import PetrowYoungBlueRanges
open Finset
open scoped Classical
namespace PetrowYoungParameters
noncomputable section

def unitsU (p A : ℕ) := (Icc 1 A).filter (fun a => a.Coprime (p^2))

lemma units_lower {p A : ℕ} (hp : p.Prime) : A ≤ 2*(unitsU p A).card := by
  classical
  let s := Icc 1 A
  let T := s.filter fun a => ¬a.Coprime (p^2)
  have hpartition : (unitsU p A).card + T.card = A := by
    rw [show unitsU p A=s.filter (fun a => a.Coprime (p^2)) from rfl,
      Finset.card_filter_add_card_filter_not]
    simp [s,Nat.card_Icc]
  have hle : T.card ≤ (unitsU p A).card := by
    apply card_le_card_of_injOn (fun n => n-1)
    · intro a ha
      have ha' := mem_Icc.mp (mem_filter.mp ha).1
      have hd : p ∣ a := by
        by_contra hn
        exact (mem_filter.mp ha).2 ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right 2)
      have hpa : p≤a := Nat.le_of_dvd ha'.1 hd
      have hminus : ¬p ∣ a-1 := by
        intro h
        have : p∣a-(a-1) := Nat.dvd_sub hd h
        rw [show a-(a-1)=1 by omega] at this
        exact hp.not_dvd_one this
      change a-1 ∈ (Icc 1 A).filter (fun n => n.Coprime (p^2))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.two_le;omega,by omega⟩,
        (hp.coprime_iff_not_dvd.mpr hminus).symm.pow_right 2⟩
    · intro a ha b hb e
      have h₁ := (mem_Icc.mp (mem_filter.mp ha).1).1
      have h₂ := (mem_Icc.mp (mem_filter.mp hb).1).1
      dsimp at e;omega
  omega

def Blen (p r : ℕ) : ℕ := ⌊(p:ℝ)^(1/(r:ℝ))⌋₊

lemma B_props {p r:ℕ} (hp:1≤p) (hr:1≤r) :
    1≤Blen p r ∧ Blen p r≤p ∧ ((Blen p r:ℕ):ℝ)^r ≤ p ∧
    (p:ℝ)^(1/(r:ℝ)) ≤ 2*(Blen p r:ℝ) := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast hp
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have r0 : (0:ℝ)<r := zero_lt_one.trans_le r1
  have z1 := Real.one_le_rpow p1 (by positivity:0≤1/(r:ℝ))
  have b1 : 1≤Blen p r := Nat.floor_pos.mpr z1
  have b2 : (Blen p r:ℝ)≤(p:ℝ)^(1/(r:ℝ)) := Nat.floor_le (by positivity)
  have zle : (p:ℝ)^(1/(r:ℝ))≤p := by
    conv_rhs => rw [←Real.rpow_one (p:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le p1 ((div_le_one r0).mpr r1)
  refine ⟨b1,by exact_mod_cast b2.trans zle,?_,?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg (Blen p r) : (0:ℝ)≤_) b2 r
    rw [← Real.rpow_natCast ((p:ℝ)^(1/(r:ℝ))) r, ← Real.rpow_mul (Nat.cast_nonneg p),
      one_div_mul_cancel r0.ne',Real.rpow_one] at hh
    exact hh
  · have hh : (p:ℝ)^(1/(r:ℝ))-1 < (Blen p r:ℝ) := Nat.sub_one_lt_floor _
    have b1' : (1:ℝ)≤Blen p r := by exact_mod_cast b1
    linarith

/-- Concrete integer parameters (A=floor(H/64B)), with all rounding losses
and the critical AH≤p² budget justified for H≤p^(1+1/(2r)). -/
theorem A_props {p H r:ℕ} (hp:p.Prime) (hr:1≤r)
    (hlo:64*Blen p r≤H) (hhi:(H:ℝ)≤(p:ℝ)^(1+1/(2*(r:ℝ)))) :
    let B:=Blen p r
    let A:=H/(64*B)
    1≤A ∧ A≤H ∧ 64*(A*B)≤H ∧ A*H≤p^2 ∧ H≤256*B*(unitsU p A).card := by
  dsimp only
  let B:=Blen p r
  let A:=H/(64*B)
  obtain ⟨hB,_,_,hB'⟩:=B_props hp.one_le hr
  have dpos : 0<64*B := by dsimp [B];positivity
  have ha : 1≤A := Nat.div_pos hlo dpos
  have hmul : (64*B)*A ≤ H := Nat.mul_div_le _ _
  refine ⟨ha,Nat.div_le_self ..,by simpa only [mul_assoc,mul_left_comm,mul_comm] using hmul,?_,?_⟩
  · have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg H : (0:ℝ)≤_) hhi 2
    have hreal : ((p:ℝ)^(1+1/(2*(r:ℝ))))^2=(p:ℝ)^2*(p:ℝ)^(1/(r:ℝ)) := by
      rw [← Real.rpow_natCast ((p:ℝ)^(1+1/(2*(r:ℝ)))) 2,←Real.rpow_mul (Nat.cast_nonneg p)]
      rw [show (1+1/(2*(r:ℝ)))*(2:ℕ)=2+1/(r:ℝ) by push_cast;ring_nf]
      rw [Real.rpow_add (by exact_mod_cast hp.pos : (0:ℝ)<p),Real.rpow_two]
    rw [hreal] at h₂
    have hBT : (p:ℝ)^2*(p:ℝ)^(1/(r:ℝ)) ≤ (p:ℝ)^2*(2*(B:ℝ)) :=
      mul_le_mul_of_nonneg_left hB' (sq_nonneg _)
    have hm : 64*(B:ℝ)*A ≤ H := by exact_mod_cast hmul
    have h0 : (0:ℝ)<B := by exact_mod_cast hB
    have hfinal : (A:ℝ)*H≤(p:ℝ)^2 := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<64*B by positivity)).mp
      calc
        _ = (64*(B:ℝ)*A)*H := by ring
        _ ≤ (H:ℝ)^2 := by rw [sq];gcongr
        _ ≤ _ := h₂.trans hBT
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (p:ℝ)) h0.le]
    exact_mod_cast hfinal
  · have ht : H < (A+1)*(64*B) := (Nat.div_lt_iff_lt_mul dpos).mp (Nat.lt_succ_self A)
    have : (A+1)*(64*B)≤(2*A)*(64*B) := Nat.mul_le_mul_right _ (by omega)
    have hh := units_lower (A:=A) hp
    exact (ht.le.trans this).trans (by nlinarith [Nat.mul_le_mul_left (128*B) hh])
end
end PetrowYoungParameters
#print axioms PetrowYoungParameters.A_props

