import PetrowYoungBlueOptimize

open Finset PetrowYoungMoment PetrowYoungParameters PetrowYoungCollision PetrowYoungOptimize PetrowYoungInterval
open scoped Classical
namespace PetrowYoungAverage
noncomputable section
set_option maxHeartbeats 700000

def avg {q:ℕ} (χ: DirichletCharacter ℂ q) (N:ZMod q) (U:Finset ℕ) (B H:ℕ) :=
  ∑ t ∈ U ×ˢ (univ:Finset (Fin B)), win χ (N-((t.1*t.2.val:ℕ):ZMod q)) H

private lemma avg_eq {p H B:ℕ} (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)) (U:Finset ℕ) :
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

/-- Clean uniform bound for the arithmetic average in the critical range. -/
theorem optimal_average (s:ℕ) (ε:ℝ) (hε:0<ε) :
    ∃ K:ℝ, 0<K ∧ ∀ (p H:ℕ) [Fact p.Prime] [NeZero (p^2)]
      (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)), χ.IsPrimitive →
      64*Blen p (s+1)≤H → (H:ℝ)≤(p:ℝ)^(1+1/(2*((s+1:ℕ):ℝ))) →
      let B:=Blen p (s+1)
      let A:=H/(64*B)
      let U:=unitsU p A
      ‖avg χ N U B H‖ ≤ (U.card:ℝ)*B*(K*(H:ℝ)^(alpha (s+1))*(p:ℝ)^(gamma (s+1) ε)) := by
  let r:=s+1
  have hr : 1≤r := by dsimp [r];omega
  obtain ⟨D,hD,hτ⟩ := PetrowYoungBlueConductor.card_divisors_le_rpow
    (show 0<2*(r:ℝ)*ε by dsimp [r];positivity)
  let c : ℝ := 4*(r:ℝ)+(r:ℝ)^(2*r)
  have c0 : 0<c := by dsimp [c,r];positivity
  let d := 256*12*D*c
  refine ⟨max 1 (d*2^s), lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro p H _ _ χ N hc hlo hhi
  let B:=Blen p r
  let A:=H/(64*B)
  let U:=unitsU p A
  let X:=‖avg χ N U B H‖
  have hp : p.Prime := Fact.out
  obtain ⟨b1,bp,bpow,bfloor⟩ := B_props hp.one_le hr
  obtain ⟨a1,aH,absmall,ahsize,ucard⟩ := A_props hp hr hlo hhi
  have b0 : (0:ℝ)<B := by exact_mod_cast b1
  have h0 : 0<H := by have : 64*B≤H := hlo;omega
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hH : (0:ℝ)<H := by exact_mod_cast h0
  have hu0 : (0:ℝ)<U.card := by
    have hz : 0<U.card := by
      have h' : H≤256*B*U.card := ucard
      by_contra! en
      rw [Nat.eq_zero_of_le_zero en,mul_zero] at h';omega
    exact_mod_cast hz
  have hu : U ⊆ Icc 1 A := Finset.filter_subset .. 
  have hcU (a) (ha:a∈U) : a.Coprime (p^2) := (mem_filter.mp ha).2
  have hAp : A≤p^2 := by
    calc A = A*1 := (Nat.mul_one _).symm
         _ ≤ A*H := Nat.mul_le_mul_left _ h0
         _ ≤ _ := ahsize
  have hdiv : (∑ a∈U, a.divisors.card :ℕ) ≤ (U.card:ℝ)*D*(p:ℝ)^(4*(r:ℝ)*ε) := by
    push_cast
    calc
      _ ≤ ∑ _a∈U, D*(p:ℝ)^(4*(r:ℝ)*ε) := by
        apply sum_le_sum;intro a ha
        obtain ⟨hapos,hale⟩ := mem_Icc.mp (hu ha)
        have hh := hτ a (by omega)
        apply hh.trans
        apply mul_le_mul_of_nonneg_left _ hD.le
        have e : (p:ℝ)^(4*(r:ℝ)*ε)=((p:ℝ)^2)^(2*(r:ℝ)*ε) := by
          rw [←Real.rpow_two (p:ℝ),←Real.rpow_mul hp0.le];congr 1;ring
        rw [e];apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
        exact_mod_cast hale.trans hAp
      _ = _ := by simp;ring
  have hE : ((6*(H+A)*(∑ a∈U, a.divisors.card):ℕ):ℝ) ≤
      12*(H:ℝ)*U.card*D*(p:ℝ)^(4*(r:ℝ)*ε) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have ha' : (A:ℝ)≤H := by exact_mod_cast aH
    calc
      _ ≤ (6*((H:ℝ)+H))*((U.card:ℝ)*D*(p:ℝ)^(4*(r:ℝ)*ε)) := by
        have hden : 6*((H:ℝ)+A) ≤ 6*((H:ℝ)+H) := by linarith
        exact mul_le_mul hden hdiv (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring
  have hM : (B:ℝ)^(2*r)*(4*(r:ℝ)*p) + ((r:ℝ)^(2*r)*(B:ℝ)^r)*(p:ℝ)^2 ≤ c*(p:ℝ)^2*(B:ℝ)^r := by
    rw [two_mul r,pow_add]
    have hb : (B:ℝ)^r≤p := bpow
    calc
      _ = ((4*(r:ℝ)*p)*(B:ℝ)^r)*(B:ℝ)^r + ((r:ℝ)^(r+r)*(B:ℝ)^r)*(p:ℝ)^2 := by ring
      _ ≤ ((4*(r:ℝ)*p)*p)*(B:ℝ)^r + ((r:ℝ)^(r+r)*(B:ℝ)^r)*(p:ℝ)^2 := by gcongr
      _ = _ := by dsimp [c];rw [two_mul r];ring
  have hraw := shifted_square_interval U N hr bp hu hcU ahsize χ hc
  rw [←avg_eq] at hraw
  let C := 12*D*c*(p:ℝ)^(2+4*(r:ℝ)*ε)
  have hr' : 2*(r-1)=2*s := by simp [r]
  have hnorm : X^(2*(s+1)) ≤ (U.card*(H:ℝ))^(2*s)*(H*U.card:ℝ)*C*(B:ℝ)^(s+1) := by
    apply hraw.trans
    rw [hr']
    calc
      _ ≤ ((U.card:ℝ)*H)^(2*s)*(12*(H:ℝ)*U.card*D*(p:ℝ)^(4*(r:ℝ)*ε))*
          (c*(p:ℝ)^2*(B:ℝ)^r) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hE (pow_nonneg (mul_nonneg hu0.le hH.le) _)) hM
            · positivity
            · positivity
      _ = _ := by dsimp [C,r];rw [Real.rpow_add hp0,Real.rpow_two];ring
  have hx := normalize s hu0 hH.le b0 (by dsimp [C];positivity) hnorm
    (show (H:ℝ) ≤ 256*(B:ℝ)*U.card by exact_mod_cast ucard)
  apply extract s hp0 hH b0 hu0 (norm_nonneg _) (show 0<d by dsimp [d];positivity) ε bfloor
  apply hx.trans_eq
  dsimp [d,C,r];ring
end
end PetrowYoungAverage
#print axioms PetrowYoungAverage.optimal_average

