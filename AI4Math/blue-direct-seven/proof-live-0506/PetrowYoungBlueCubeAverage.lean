import PetrowYoungBlueCubeParams
import PetrowYoungBlueOddMoment
open Finset PetrowYoungParameters PetrowYoungInterval PetrowYoungOptimize PetrowYoungComposite PetrowYoungGeneral PetrowYoungAverage
open scoped Classical
namespace PetrowYoungGeneral
noncomputable section
set_option maxHeartbeats 900000
theorem cube_M {p:ℕ} (hp:p.Prime) [NeZero (p^3)] (χ:DirichletCharacter ℂ (p^3)) (hc:χ.IsPrimitive) :
    let q:=p^3
    let B:=Blen q 4
    (∑ x:ZMod q,‖∑ j:Fin B,χ (x-sh (p:=q) j)‖^4)≤18*(q:ℝ)*(B:ℝ)^2:=by
  letI :Fact p.Prime:=⟨hp⟩
  let B:=Blen (p^3) 4
  have hB:B≤p:=cube_moment_box hp
  have hbound {q:ℕ} [NeZero q] (eq:q=(p^1)^2*p) (χ:DirichletCharacter ℂ q) (hc:χ.IsPrimitive):
    (∑ x:ZMod q,‖∑ j:Fin B,χ (x-sh (p:=q) j)‖^4) ≤ 2*Real.sqrt (q:ℝ)*(B:ℝ)^4+16*(B:ℝ)^2*q:=by
    subst q;exact PetrowYoungOddComplete.quartic (k:=1) (by decide) hB χ hc
  have h:=hbound (q:=p^3) (by ring) χ hc
  apply h.trans
  have bp:= (B_props (p:=p^3) (Nat.one_le_pow _ _ hp.one_le) (by decide:1≤4)).2.2.1
  have hb:(B:ℝ)^2≤Real.sqrt ((p^3:ℕ):ℝ):=Real.le_sqrt_of_sq_le (by simpa only [←pow_mul,show 2*2=4 by decide] using bp)
  have hh:=mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg ((p^3:ℕ):ℝ))
  rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (B:ℝ))]

theorem cube_average {ε:ℝ} (hε:0<ε) :
    ∃ K:ℝ,0<K ∧ ∀ (p H:ℕ) (hp:p.Prime) [NeZero (p^3)] (χ:DirichletCharacter ℂ (p^3)) (hc:χ.IsPrimitive)
      (N:ZMod (p^3)),64*Blen (p^3) 4≤H → (H:ℝ)≤((p^3:ℕ):ℝ)^(5/8:ℝ) →
      let q:=p^3
      let B:=Blen q 4
      let A:=H/(64*B)
      let U:=unitsU p A
      ‖avg χ N U B H‖≤(U.card:ℝ)*B*(K*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε)):=by
  obtain ⟨D,hD,hτ⟩:=PetrowYoungBlueConductor.card_divisors_le_rpow (ε:=4*ε) (by positivity)
  let d:ℝ:=256*12*18*D
  refine ⟨max 1 (d*2^1),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro p H hp _ χ hc N hlo hhi
  let q:=p^3
  let B:=Blen q 4
  let A:=H/(64*B)
  let U:=unitsU p A
  let X:=‖avg χ N U B H‖
  have q1:1≤q:=Nat.one_le_pow _ _ hp.one_le
  have q0:(0:ℝ)<q:=by exact_mod_cast (show 0<q by omega)
  obtain ⟨b1,_,_,bf⟩:=B_props (p:=q) q1 (by decide:1≤4)
  obtain ⟨a1,aH,hab,ah,uH⟩:=paramsQ hp q1 hlo hhi
  have b0:(0:ℝ)<B:=by exact_mod_cast b1
  have hpos:0<H:=by change 64*B≤H at hlo;change 1≤B at b1;omega
  have h0:(0:ℝ)<H:=by exact_mod_cast hpos
  have uu:0<U.card:=by change H≤256*B*U.card at uH;by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,mul_zero] at uH;omega
  have u0:(0:ℝ)<U.card:=by exact_mod_cast uu
  have hu:U⊆Icc 1 A:=filter_subset ..
  have cop a (ha:a∈U):a.Coprime q:=by
    change a.Coprime (p^3);rw [Nat.coprime_pow_right_iff (by decide:0<3)]
    exact (Nat.coprime_pow_right_iff (by decide:0<2) a p).mp (mem_filter.mp ha).2
  have hA:A≤q:=(by calc A=A*1:=(Nat.mul_one _).symm
                        _ ≤ A*H:=Nat.mul_le_mul_left _ hpos
                        _ ≤ q:=ah)
  have hdiv:((∑ a∈U,a.divisors.card:ℕ):ℝ)≤(U.card:ℝ)*D*(q:ℝ)^(4*ε):=by
    push_cast
    calc
      _ ≤ ∑ _a∈U,D*(q:ℝ)^(4*ε):=by
        apply sum_le_sum;intro a ha;obtain ⟨hp',hal⟩:=mem_Icc.mp (hu ha)
        exact (hτ a (by omega)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hal.trans hA) (by positivity)) hD.le)
      _ = _ :=by simp;ring
  have hE:((6*(H+A)*(∑ a∈U,a.divisors.card):ℕ):ℝ)≤12*(H:ℝ)*U.card*D*(q:ℝ)^(4*ε):=by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have HA:(A:ℝ)≤H:=by exact_mod_cast aH
    calc
      _ ≤ (6*((H:ℝ)+H))*((U.card:ℝ)*D*(q:ℝ)^(4*ε)):=mul_le_mul (by linarith) hdiv (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hm:=cube_M hp χ hc
  have hw:=amplifiedQ (r:=2) U N (by decide) hu cop ah χ hm
  rw [←avg_eq_general] at hw
  let C:=12*18*D*(q:ℝ)^(4*ε)*q
  have hn:X^(2*(1+1))≤((U.card:ℝ)*H)^(2*1)*(H*U.card:ℝ)*C*(B:ℝ)^(1+1):=by
    apply hw.trans
    calc
      _ ≤ ((U.card:ℝ)*H)^(2*(2-1))*(12*(H:ℝ)*U.card*D*(q:ℝ)^(4*ε))*(18*(q:ℝ)*(B:ℝ)^2):=by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)
      _ = _ := by dsimp [C];norm_num;ring
  have hx:=normalize_cost 1 u0 h0.le b0 (show 0≤C by dsimp [C];positivity) hn (show (H:ℝ)≤256*(B:ℝ)*U.card by exact_mod_cast uH)
  let P:=(q:ℝ)^(1/2:ℝ)
  have ep:P^(1/((1+1:ℕ):ℝ))≤2*B:=by
    dsimp [P];rw [←Real.rpow_mul q0.le];norm_num;simpa using bf
  have e2:P^(2+4*((1+1:ℕ):ℝ)*ε)=(q:ℝ)^(4*ε)*(q:ℝ):=by
    dsimp [P];rw [←Real.rpow_mul q0.le,show (1/2:ℝ)*(2+4*2*ε)=4*ε+1 by ring,Real.rpow_add q0,Real.rpow_one]
  have hfinal:=extract 1 (show 0<P by dsimp [P];positivity) h0 b0 u0 (norm_nonneg _) (show 0<d by dsimp [d];positivity) ε ep (hx.trans_eq (by rw [e2];dsimp [C,d];ring))
  have eg:P^(gamma (1+1) ε)=(q:ℝ)^(3/16+ε):=by dsimp [P];rw [←Real.rpow_mul q0.le];congr 1;norm_num [gamma];ring
  simpa only [eg,show alpha (1+1)=(1/2:ℝ) by norm_num [alpha]] using hfinal
end
end PetrowYoungGeneral
#print axioms PetrowYoungGeneral.cube_average