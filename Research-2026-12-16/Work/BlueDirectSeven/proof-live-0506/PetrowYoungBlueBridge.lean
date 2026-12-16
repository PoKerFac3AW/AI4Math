import PetrowYoungBlueCompositeTools
open Finset PetrowYoungMoment PetrowYoungParameters PetrowYoungCollision PetrowYoungOptimize PetrowYoungInterval PetrowYoungAverage
open PetrowYoungComposite
open scoped Classical
namespace PetrowYoungBridge
noncomputable section
set_option maxHeartbeats 850000
/-- Optimal complete-window average for every powerful cube-free modulus p². -/
def momentOK (p r:ℕ) [NeZero (p^2)] (χ:DirichletCharacter ℂ (p^2)) : Prop :=
  let B:=Blen p r
  (∑ x:ZMod (p^2), ‖∑ j:Fin B,χ (x-shift (p:=p) j)‖^(2*r))≤
    ((p*(2*r)*2^(2*r)*p.divisors.card^(4*r)*B^(2*r) + r^(2*r)*B^r*p^2:ℕ):ℝ)

theorem average_from_moment (s:ℕ) (E:ℕ→Prop)
    (family:∀ (p:ℕ) [NeZero p] [NeZero (p^2)],1<p → E p → ∀ χ:DirichletCharacter ℂ (p^2), χ.IsPrimitive → momentOK p (s+1) χ)
    (ε:ℝ) (hε:0<ε) :
    ∃ K:ℝ, 0<K ∧ ∀ (p H:ℕ) [NeZero p] [NeZero (p^2)] (hp:1<p) (hs:E p)
      (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)), χ.IsPrimitive →
      64*Blen p (s+1)≤H → (H:ℝ)≤(p:ℝ)^(1+1/(2*((s+1:ℕ):ℝ))) →
      let B:=Blen p (s+1)
      let A:=H/(64*B)
      let U:=unitsU p A
      ‖avg χ N U B H‖ ≤ (U.card:ℝ)*B*(K*(H:ℝ)^(alpha (s+1))*(p:ℝ)^(gamma (s+1) ε)) := by
  let r:=s+1
  have hr : 1≤r := by dsimp [r];omega
  let δ := (r:ℝ)*ε/((r:ℝ)+1)
  have hδ:0<δ := by dsimp [δ,r];positivity
  obtain ⟨D,hD,hτ⟩ := PetrowYoungBlueConductor.card_divisors_le_rpow
    hδ
  let c : ℝ := (2*(r:ℝ))*2^(2*r)+(r:ℝ)^(2*r)
  have c0 : 0<c := by dsimp [c,r];positivity
  let d := 256*12*D*c*D^(4*r+2)
  refine ⟨max 1 (d*2^s), lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro p H _ _ hp hs χ N hc hlo hhi
  let B:=Blen p r
  let A:=H/(64*B)
  let U:=unitsU p A
  let X:=‖avg χ N U B H‖
  obtain ⟨b1,bp,bpow,bfloor⟩ := B_props (p:=p) (by omega) hr
  obtain ⟨a1,aH,absmall,ahsize,ucard⟩ := params hp hr hlo hhi
  have b0 : (0:ℝ)<B := by exact_mod_cast b1
  have h0 : 0<H := by have : 64*B≤H := hlo;omega
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hH : (0:ℝ)<H := by exact_mod_cast h0
  have hu0 : (0:ℝ)<U.card := by
    have hz : 0<U.card := by
      have h' : H≤256*B*p.divisors.card^2*U.card := ucard
      by_contra! en
      rw [Nat.eq_zero_of_le_zero en,mul_zero] at h';omega
    exact_mod_cast hz
  have hu : U ⊆ Icc 1 A := Finset.filter_subset .. 
  have hcU (a) (ha:a∈U) : a.Coprime (p^2) := (mem_filter.mp ha).2
  have hAp : A≤p^2 := by
    calc A = A*1 := (Nat.mul_one _).symm
         _ ≤ A*H := Nat.mul_le_mul_left _ h0
         _ ≤ _ := ahsize
  have hdiv : (∑ a∈U, a.divisors.card :ℕ) ≤ (U.card:ℝ)*D*(p:ℝ)^(2*δ) := by
    push_cast
    calc
      _ ≤ ∑ _a∈U, D*(p:ℝ)^(2*δ) := by
        apply sum_le_sum;intro a ha
        obtain ⟨hapos,hale⟩ := mem_Icc.mp (hu ha)
        have hh := hτ a (by omega)
        apply hh.trans
        apply mul_le_mul_of_nonneg_left _ hD.le
        have e : (p:ℝ)^(2*δ)=((p:ℝ)^2)^δ := by
          rw [←Real.rpow_two (p:ℝ),←Real.rpow_mul hp0.le]
        rw [e];apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
        exact_mod_cast hale.trans hAp
      _ = _ := by simp;ring
  have hE : ((6*(H+A)*(∑ a∈U, a.divisors.card):ℕ):ℝ) ≤
      12*(H:ℝ)*U.card*D*(p:ℝ)^(2*δ) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have ha' : (A:ℝ)≤H := by exact_mod_cast aH
    calc
      _ ≤ (6*((H:ℝ)+H))*((U.card:ℝ)*D*(p:ℝ)^(2*δ)) := by
        have hden : 6*((H:ℝ)+A) ≤ 6*((H:ℝ)+H) := by linarith
        exact mul_le_mul hden hdiv (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring
  let T:ℝ:=p.divisors.card
  have T1 : 1≤T := by
    have h : 1≤p.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne p⟩⟩
    dsimp [T];exact_mod_cast h
  have hT: 1≤T^(4*r) := one_le_pow₀ T1
  have hM0 : (∑ x:ZMod (p^2), ‖∑ j:Fin B,χ (x-shift (p:=p) j)‖^(2*r))≤ ((p*(2*r)*2^(2*r)*p.divisors.card^(4*r)*B^(2*r)+r^(2*r)*B^r*p^2:ℕ):ℝ) := family p hp hs χ hc
  have hM : (∑ x:ZMod (p^2), ‖∑ j:Fin B,χ (x-shift (p:=p) j)‖^(2*r)) ≤
      c*(p:ℝ)^2*T^(4*r)*(B:ℝ)^r := by
    apply hM0.trans
    push_cast
    change (p:ℝ)*(2*(r:ℝ))*2^(2*r)*T^(4*r)*(B:ℝ)^(2*r) +
      (r:ℝ)^(2*r)*(B:ℝ)^r*(p:ℝ)^2 ≤ _
    have hb : (B:ℝ)^r≤p := bpow
    calc
      _ = ((p:ℝ)*(2*(r:ℝ))*2^(2*r)*T^(4*r)*(B:ℝ)^r)*(B:ℝ)^r +
          (r:ℝ)^(2*r)*(B:ℝ)^r*(p:ℝ)^2*1 := by rw [show (B:ℝ)^(2*r)=(B:ℝ)^r*(B:ℝ)^r by rw [two_mul,pow_add]];ring
      _ ≤ ((p:ℝ)*(2*(r:ℝ))*2^(2*r)*T^(4*r)*(B:ℝ)^r)*p +
          (r:ℝ)^(2*r)*(B:ℝ)^r*(p:ℝ)^2*T^(4*r) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hb (by dsimp [T];positivity)
        · exact mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by dsimp [c];ring
  have hraw := amplified U N hr hu hcU ahsize χ hM
  rw [←avg_eq_composite] at hraw
  let C := 12*D*c*(p:ℝ)^(2*δ)*(p:ℝ)^2*T^(4*r)
  have hr' : 2*(r-1)=2*s := by simp [r]
  have hnorm : X^(2*(s+1)) ≤ (U.card*(H:ℝ))^(2*s)*(H*U.card:ℝ)*C*(B:ℝ)^(s+1) := by
    apply hraw.trans
    rw [hr']
    calc
      _ ≤ ((U.card:ℝ)*H)^(2*s)*(12*(H:ℝ)*U.card*D*(p:ℝ)^(2*δ))*
          (c*(p:ℝ)^2*T^(4*r)*(B:ℝ)^r) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hE (pow_nonneg (mul_nonneg hu0.le hH.le) _)) le_rfl
            · positivity
            · positivity
      _ = _ := by dsimp [C,r];ring
  have hx := normalize_cost s hu0 hH.le b0 (by dsimp [C,T];positivity) hnorm
    (show (H:ℝ) ≤ (256*T^2)*(B:ℝ)*U.card from by
      have hu' : (H:ℝ) ≤ 256*(B:ℝ)*T^2*U.card := by dsimp [T];exact_mod_cast ucard
      linarith only [hu'])
  have pt : T≤D*(p:ℝ)^δ := hτ p (by omega)
  have hcost : T^(4*r+2)*(p:ℝ)^(2*δ)*(p:ℝ)^2 ≤ D^(4*r+2)*(p:ℝ)^(2+4*(r:ℝ)*ε) := by
    calc
      _ ≤ (D*(p:ℝ)^δ)^(4*r+2)*(p:ℝ)^(2*δ)*(p:ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by dsimp [T];positivity) pt _
      _ = _ := by
        rw [mul_pow,←Real.rpow_natCast ((p:ℝ)^δ) (4*r+2),←Real.rpow_mul hp0.le,
          mul_assoc,mul_assoc,←Real.rpow_two (p:ℝ),←Real.rpow_add hp0,←Real.rpow_add hp0]
        congr 2
        dsimp [δ];push_cast;field_simp;ring
  apply extract s hp0 hH b0 hu0 (norm_nonneg _) (show 0<d by dsimp [d];positivity) ε bfloor
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (256*(H:ℝ)^(2*s)*12*D*c)*(T^(4*r+2)*(p:ℝ)^(2*δ)*(p:ℝ)^2) := by
      dsimp [C];rw [pow_add];ring
    _ ≤ (256*(H:ℝ)^(2*s)*12*D*c)*(D^(4*r+2)*(p:ℝ)^(2+4*(r:ℝ)*ε)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by dsimp [d,r];ring
end
end PetrowYoungBridge
#print axioms PetrowYoungBridge.average_from_moment
