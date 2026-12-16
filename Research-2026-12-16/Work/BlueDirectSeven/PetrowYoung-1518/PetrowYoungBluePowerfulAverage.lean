import PetrowYoungBluePowerfulScaled
open Finset PetrowYoungParameters PetrowYoungInterval PetrowYoungOptimize PetrowYoungComposite PetrowYoungGeneral PetrowYoungAverage
open scoped Classical
namespace PetrowYoungCRT
noncomputable section
set_option maxHeartbeats 1000000
theorem powerful_average {ε:ℝ} (hε:0<ε) :
    ∃ K:ℝ,0<K ∧ ∀ (q H:ℕ) [NeZero q] (hq:1<q) (hwq:powerful q) (χ:DirichletCharacter ℂ q) (hc:χ.IsPrimitive)
      (N:ZMod q),64*Blen q 4≤H → (H:ℝ)≤((q:ℕ):ℝ)^(5/8:ℝ) →
      let B:=Blen q 4
      let A:=H/(64*B)
      let U:=unitsU q A
      ‖avg χ N U B H‖≤(U.card:ℝ)*B*(K*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε)):=by
  let δ:=ε/3
  have hd0:0<δ:=by dsimp [δ];positivity
  obtain ⟨D,hD,hτ⟩:=PetrowYoungBlueConductor.card_divisors_le_rpow (ε:=δ) hd0
  let d:ℝ:=256*12*48*D^12
  refine ⟨max 1 (d*2^1),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro q H _ hq hwq χ hc N hlo hhi
  let τ:ℝ:=q.divisors.card
  let B:=Blen q 4
  let A:=H/(64*B)
  let U:=unitsU q A
  let X:=‖avg χ N U B H‖
  have q1:1≤q:=by omega
  have q0:(0:ℝ)<q:=by exact_mod_cast (show 0<q by omega)
  obtain ⟨b1,_,_,bf⟩:=B_props (p:=q) q1 (by decide:1≤4)
  obtain ⟨a1,aH,hab,ah,uH⟩:=params_powerful hlo hhi
  have b0:(0:ℝ)<B:=by exact_mod_cast b1
  have hpos:0<H:=by change 64*B≤H at hlo;change 1≤B at b1;omega
  have h0:(0:ℝ)<H:=by exact_mod_cast hpos
  have uu:0<U.card:=by change H≤256*B*q.divisors.card^2*U.card at uH;by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,mul_zero] at uH;omega
  have u0:(0:ℝ)<U.card:=by exact_mod_cast uu
  have hu:U⊆Icc 1 A:=filter_subset ..
  have cop a (ha:a∈U):a.Coprime q:=by
    exact (Nat.coprime_pow_right_iff (by decide:0<2) a q).mp (mem_filter.mp ha).2
  have hA:A≤q:=(by calc A=A*1:=(Nat.mul_one _).symm
                        _ ≤ A*H:=Nat.mul_le_mul_left _ hpos
                        _ ≤ q:=ah)
  have hdiv:((∑ a∈U,a.divisors.card:ℕ):ℝ)≤(U.card:ℝ)*D*(q:ℝ)^δ:=by
    push_cast
    calc
      _ ≤ ∑ _a∈U,D*(q:ℝ)^δ:=by
        apply sum_le_sum;intro a ha;obtain ⟨hp',hal⟩:=mem_Icc.mp (hu ha)
        exact (hτ a (by omega)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hal.trans hA) hd0.le) hD.le)
      _ = _ :=by simp;ring
  have hE:((6*(H+A)*(∑ a∈U,a.divisors.card):ℕ):ℝ)≤12*(H:ℝ)*U.card*D*(q:ℝ)^δ:=by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have HA:(A:ℝ)≤H:=by exact_mod_cast aH
    calc
      _ ≤ (6*((H:ℝ)+H))*((U.card:ℝ)*D*(q:ℝ)^δ):=mul_le_mul (by linarith) hdiv (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hm:=powerful_M hq hwq χ hc
  have hw:=amplifiedQ (r:=2) U N (by decide) hu cop ah χ hm
  rw [←avg_eq_general] at hw
  let C:=12*48*D*(q:ℝ)^δ*τ^9*q
  have hn:X^(2*(1+1))≤((U.card:ℝ)*H)^(2*1)*(H*U.card:ℝ)*C*(B:ℝ)^(1+1):=by
    apply hw.trans
    calc
      _ ≤ ((U.card:ℝ)*H)^(2*(2-1))*(12*(H:ℝ)*U.card*D*(q:ℝ)^δ)*(48*τ^9*(q:ℝ)*(B:ℝ)^2):=by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)
      _ = _ := by dsimp [C];norm_num;ring
  have hx:=normalize_cost 1 u0 h0.le b0 (show 0≤C by dsimp [C];positivity) hn (show (H:ℝ)≤(256*τ^2)*(B:ℝ)*U.card by dsimp [τ];push_cast;exact_mod_cast (by simpa only [mul_right_comm,mul_assoc,mul_comm,mul_left_comm] using uH : H≤(256*q.divisors.card^2)*B*U.card))
  let P:=(q:ℝ)^(1/2:ℝ)
  have ep:P^(1/((1+1:ℕ):ℝ))≤2*B:=by
    dsimp [P];rw [←Real.rpow_mul q0.le];norm_num;simpa using bf
  have e2:P^(2+4*((1+1:ℕ):ℝ)*ε)=(q:ℝ)^(4*ε)*(q:ℝ):=by
    dsimp [P];rw [←Real.rpow_mul q0.le,show (1/2:ℝ)*(2+4*2*ε)=4*ε+1 by ring,Real.rpow_add q0,Real.rpow_one]
  have hτ11:τ^11≤D^11*(q:ℝ)^(11*δ):=by
    have ht:=pow_le_pow_left₀ (Nat.cast_nonneg q.divisors.card) (hτ q (by omega)) 11
    rw [mul_pow,←Real.rpow_natCast ((q:ℝ)^δ) 11,←Real.rpow_mul q0.le] at ht
    simpa only [Nat.cast_ofNat,mul_comm δ (11:ℝ),τ] using ht
  have hcost:(256*τ^2)*H^(2*1)*C≤(d*(H:ℝ)^(2*1))*P^(2+4*((1+1:ℕ):ℝ)*ε):=by
    rw [e2,show 4*ε=11*δ+δ by dsimp [δ];ring,Real.rpow_add q0]
    dsimp only [d,C]
    nlinarith only [mul_le_mul_of_nonneg_right hτ11 (show 0≤(H:ℝ)^(2*1)*D*(q:ℝ)^δ*q by positivity)]
  have hfinal:=extract 1 (show 0<P by dsimp [P];positivity) h0 b0 u0 (norm_nonneg _) (show 0<d by dsimp [d];positivity) ε ep (hx.trans (mul_le_mul_of_nonneg_left hcost (by positivity)))
  have eg:P^(gamma (1+1) ε)=(q:ℝ)^(3/16+ε):=by dsimp [P];rw [←Real.rpow_mul q0.le];congr 1;norm_num [gamma];ring
  simpa only [eg,show alpha (1+1)=(1/2:ℝ) by norm_num [alpha]] using hfinal
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.powerful_average