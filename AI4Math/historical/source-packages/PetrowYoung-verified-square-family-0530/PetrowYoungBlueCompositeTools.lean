import PetrowYoungBlueSquarefreeMoment
import PetrowYoungBlueAverage
import PetrowYoungBlueEdges
import PetrowYoungBlueDensity
open Finset PetrowYoungParameters PetrowYoungInterval PetrowYoungCollision PetrowYoungMoment PetrowYoungOptimize PetrowYoungAmplification PetrowYoungAverage PetrowYoungDensity
open scoped Classical
namespace PetrowYoungComposite
noncomputable section
set_option maxHeartbeats 700000
/-- Character amplification on any positive square modulus. The only arithmetic
input is the explicitly stated unweighted complete moment bound M. -/
theorem amplified {H p A B r:ℕ} [NeZero (p^2)]
    (U : Finset ℕ) (N : ZMod (p^2)) (hr : 0<r)
    (hU : U ⊆ Icc 1 A) (hu : ∀ a∈U, a.Coprime (p^2)) (hsize : A*H≤p^2)
    (χ : DirichletCharacter ℂ (p^2)) {M:ℝ}
    (hM : (∑ x:ZMod (p^2), ‖∑ j:Fin B,χ (x-shift (p:=p) j)‖^(2*r))≤M) :
    ‖∑ a ∈ U, ∑ i : Fin H, ∑ j : Fin B, χ ((N+(i.val:ZMod (p^2)))-(a:ZMod (p^2))*shift (p:=p) j)‖^(2*r) ≤
    ((U.card:ℝ)*H)^(2*(r-1)) *
    (6*(H+A : ℕ)*(∑ a∈U, a.divisors.card) : ℕ) *
    M := by
  classical
  let s := U ×ˢ (univ:Finset (Fin H))
  let φ (t:ℕ × Fin H) : ZMod (p^2) := (t.1:ZMod (p^2))⁻¹*(N+t.2.val)
  let F (x:ZMod (p^2)) : ℝ := ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖
  let Y (t:ℕ × Fin H) := ∑ j : Fin B, χ (N+t.2.val-(t.1:ZMod (p^2))*shift (p:=p) j)
  have hF (x) : 0≤ F x := norm_nonneg _
  have hs : ‖∑ t ∈ s, Y t‖ ≤ ∑ t ∈ s, F (φ t) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro t ht
    have hu' := (ZMod.isUnit_iff_coprime t.1 (p^2)).2 <| hu _ (mem_product.mp ht).1
    have he : Y t = χ (t.1:ZMod (p^2))*∑ j : Fin B, χ (φ t-shift (p:=p) j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← map_mul]
      dsimp [φ]
      rw [mul_sub,← mul_assoc,ZMod.mul_inv_of_unit _ hu',one_mul]
    rw [he,norm_mul]
    obtain ⟨u,huu⟩ := hu'
    rw [← huu,χ.unit_norm_eq_one,one_mul]
  have hE : ∑ x, (mult s φ x:ℝ)^2 ≤ (6*(H+A)*(∑ a∈U, a.divisors.card):ℕ) := by
    exact_mod_cast interval_energy U N hU hu hsize
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hs (2*r)).trans (weighted_amplify s φ F hF hr)
  have hs' : (s.card:ℝ)=(U.card:ℝ)*H := by simp [s,card_product]
  rw [hs'] at ht
  have w0 : 0 ≤ ((U.card:ℝ)*H)^(2*(r-1)) := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have e0 : (0:ℝ) ≤ ((6*(H+A)*(∑ a∈U, a.divisors.card):ℕ):ℝ) := Nat.cast_nonneg _
  have mom0 : 0 ≤ ∑ x, F x ^ (2*r) := Finset.sum_nonneg fun x _ => pow_nonneg (hF x) _
  have hS := mul_le_mul (mul_le_mul_of_nonneg_left hE w0) hM mom0 (mul_nonneg w0 e0)
  simpa only [s,Y,sum_product] using ht.trans hS

lemma avg_eq_composite {p H B:ℕ} (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)) (U:Finset ℕ) :
    avg χ N U B H =
    ∑ a∈U, ∑ i:Fin H, ∑ j:Fin B, χ ((N+(i.val:ZMod (p^2)))-(a:ZMod (p^2))*shift (p:=p) j) := by
  classical
  simp only [avg,sum_product,win]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ => ∑ j:Fin B, χ (N-((a*j.val:ℕ):ZMod (p^2))+(i:ZMod (p^2)))) H]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  simp only [shift,Nat.cast_mul];ring

theorem params {p H r:ℕ} (hp:1<p) (hr:1≤r)
    (hlo:64*Blen p r≤H) (hhi:(H:ℝ)≤(p:ℝ)^(1+1/(2*(r:ℝ)))) :
    let B:=Blen p r
    let A:=H/(64*B)
    1≤A ∧ A≤H ∧ 64*(A*B)≤H ∧ A*H≤p^2 ∧ H≤256*B*p.divisors.card^2*(unitsU p A).card := by
  dsimp only
  let B:=Blen p r
  let A:=H/(64*B)
  obtain ⟨hB,_,_,hB'⟩:=B_props (p:=p) (by omega) hr
  have dpos : 0<64*B := by dsimp [B];positivity
  have ha : 1≤A := Nat.div_pos hlo dpos
  have hmul : (64*B)*A ≤ H := Nat.mul_div_le _ _
  refine ⟨ha,Nat.div_le_self ..,by simpa only [mul_assoc,mul_left_comm,mul_comm] using hmul,?_,?_⟩
  · have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg H : (0:ℝ)≤_) hhi 2
    have hreal : ((p:ℝ)^(1+1/(2*(r:ℝ))))^2=(p:ℝ)^2*(p:ℝ)^(1/(r:ℝ)) := by
      rw [← Real.rpow_natCast ((p:ℝ)^(1+1/(2*(r:ℝ)))) 2,←Real.rpow_mul (Nat.cast_nonneg p)]
      rw [show (1+1/(2*(r:ℝ)))*(2:ℕ)=2+1/(r:ℝ) by push_cast;ring_nf]
      rw [Real.rpow_add (by exact_mod_cast (show 0<p by omega) : (0:ℝ)<p),Real.rpow_two]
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
    have hh := density_units (m:=p) (by omega) ha
    exact (ht.le.trans this).trans (by nlinarith [Nat.mul_le_mul_left (128*B) hh])
theorem normalize_cost (s:ℕ) {X U H B C T:ℝ} (hu:0<U) (hH:0≤H) (hb:0<B) (hc:0≤C)
    (h : X^(2*(s+1)) ≤ (U*H)^(2*s)*(H*U)*C*B^(s+1))
    (hU : H≤T*B*U) :
    X^(2*(s+1))*B^s ≤ (U*B)^(2*(s+1)) * (T*H^(2*s)*C) := by
  calc
    _ ≤ ((U*H)^(2*s)*(H*U)*C*B^(s+1))*B^s := mul_le_mul_of_nonneg_right h (pow_nonneg hb.le _)
    _ = ((U*H)^(2*s)*U*C*B^(s+1)*B^s)*H := by ring
    _ ≤ ((U*H)^(2*s)*U*C*B^(s+1)*B^s)*(T*B*U) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by simp only [Nat.mul_add,Nat.mul_one,pow_add,mul_pow,pow_succ];ring

private lemma simple {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N:ZMod q) (H:ℕ) :
    ‖win χ N H‖≤H := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, (1:ℝ) := sum_le_sum fun i _ => χ.norm_le_one _
    _ = _ := by simp

theorem small_composite {p H r:ℕ} [NeZero (p^2)] (hp:1<p) (hr:1≤r) (ε:ℝ) (he:0<ε)
    (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)) (hh:H<64*Blen p r) :
    ‖win χ N H‖ ≤ 64*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have rr : (1:ℝ)≤r := by exact_mod_cast hr
  have rpos := zero_lt_one.trans_le rr
  by_cases H0 : H=0
  · subst H;simp [win];positivity
  have hpos : 0<(H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H0
  have hB : (Blen p r:ℝ) ≤ (p:ℝ)^(1/(r:ℝ)) := Nat.floor_le (by positivity)
  have h' : (H:ℝ)≤64*(p:ℝ)^(1/(r:ℝ)) :=
    (show (H:ℝ)≤64*(Blen p r:ℝ) by exact_mod_cast hh.le).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hpow := Real.rpow_le_rpow hpos.le h' (by positivity: 0≤1/(r:ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ←Real.rpow_mul (Nat.cast_nonneg p)] at hpow
  have e : (1/(r:ℝ))*(1/r)≤gamma r ε := by
    dsimp [gamma];field_simp; nlinarith [mul_nonneg he.le (sq_nonneg (r:ℝ))]
  have h64 : (64:ℝ)^(1/(r:ℝ))≤64 := by
    conv_rhs => rw [←Real.rpow_one (64:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one rpos).mpr rr)
  have hQ := Real.rpow_le_rpow_of_exponent_le p1 e
  have hhpow := hpow.trans (mul_le_mul h64 hQ (by positivity) (by norm_num))
  apply (simple χ N H).trans
  calc
    (H:ℝ) = (H:ℝ)^(alpha r)*(H:ℝ)^(1/(r:ℝ)) := by
      rw [← Real.rpow_add hpos,show alpha r+1/(r:ℝ)=1 by dsimp [alpha];ring,Real.rpow_one]
    _ ≤ (H:ℝ)^(alpha r)*(64*(p:ℝ)^(gamma r ε)) := mul_le_mul_of_nonneg_left hhpow (by positivity)
    _ = _ := by ring

theorem long_composite {p H r:ℕ} [NeZero (p^2)] (hp:1<p) (hr:1≤r) (ε:ℝ) (he:0<ε)
    (χ:DirichletCharacter ℂ (p^2)) (hc:χ.IsPrimitive) (N:ZMod (p^2))
    (hh:(p:ℝ)^(1+1/(2*(r:ℝ))) ≤ H) :
    ‖win χ N H‖ ≤ (1+ε⁻¹)*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have ppos := zero_lt_one.trans_le p1
  have rr : (1:ℝ)≤r := by exact_mod_cast hr
  have rpos := zero_lt_one.trans_le rr
  have hα : 0≤alpha r := by dsimp [alpha]; rw [sub_nonneg,div_le_iff₀ rpos];linarith
  have hhα := Real.rpow_le_rpow (Real.rpow_nonneg ppos.le _) hh hα
  rw [←Real.rpow_mul ppos.le] at hhα
  have e : (1+1/(2*(r:ℝ)))*alpha r+gamma r ε=1+2*ε := by
    dsimp [alpha,gamma];field_simp <;> ring
  have hlog : 1+Real.log ((p:ℝ)^2) ≤ (1+ε⁻¹)*(p:ℝ)^(2*ε) := by
    have hh₁ := Real.log_natCast_le_rpow_div p (show 0<2*ε by positivity)
    have hh₂ := Real.one_le_rpow p1 (show 0≤2*ε by positivity)
    rw [Real.log_pow,add_mul,one_mul];push_cast
    field_simp at hh₁ ⊢; nlinarith
  have hq : 1<p^2 := by nlinarith
  have hPV := PetrowYoungPV.primitive_polya_vinogradov hq χ hc N H
  rw [Nat.cast_pow,Real.sqrt_sq ppos.le] at hPV
  apply hPV.trans
  calc
    _ ≤ (p:ℝ)*((1+ε⁻¹)*(p:ℝ)^(2*ε)) := mul_le_mul_of_nonneg_left hlog ppos.le
    _ = (1+ε⁻¹)*(p:ℝ)^((1+1/(2*(r:ℝ)))*alpha r)*(p:ℝ)^(gamma r ε) := by
      rw [mul_assoc,←Real.rpow_add ppos,e,Real.rpow_add ppos,Real.rpow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhα (by positivity)) (by positivity)

end
end PetrowYoungComposite
#print axioms PetrowYoungComposite.params
#print axioms PetrowYoungComposite.amplified
