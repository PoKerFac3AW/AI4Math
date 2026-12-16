import PetrowYoungBlueBridgeWindow
import PetrowYoungBlueQuarticMoment
open Finset PetrowYoungOptimize PetrowYoungInterval PetrowYoungParameters PetrowYoungBridge PetrowYoungBlue
open scoped Classical
namespace PetrowYoungFourth
noncomputable section
set_option maxHeartbeats 750000
theorem optimal_box {p:ℕ} (hp:p.Prime) : Blen (p^2) 2≤p := by
  have hp1:1≤p^2 := Nat.one_le_pow _ _ hp.one_le
  have h:((Blen (p^2) 2:ℕ):ℝ)^2≤(p^2:ℕ) := (B_props hp1 (by decide:1≤2)).2.2.1
  have hx:(Blen (p^2) 2)^2≤p^2 := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_left (by decide:2≠0)).1 hx

/-- All primes including 2; the entire Burgess r=2 interval range modulo
p^4, the first noncubefree-level family. Constants are uniform in p. -/
theorem prime_fourth {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (p:ℕ) (hp:p.Prime) [NeZero ((p^2)^2)],
      ∀ χ:DirichletCharacter ℂ ((p^2)^2), χ.IsPrimitive → ∀ (H:ℕ) (N:ZMod ((p^2)^2)),
      ‖win χ N H‖≤ C*(H:ℝ)^(1/2:ℝ)*(((p^2)^2:ℕ):ℝ)^(3/16+ε) := by
  let E (m:ℕ) := ∃p:ℕ,p.Prime ∧ m=p^2
  have family (m:ℕ) [NeZero m] [NeZero (m^2)] (hm:1<m) (hE:E m) (χ:DirichletCharacter ℂ (m^2))
      (hc:χ.IsPrimitive) : momentOK m 2 χ := by
    obtain ⟨p,hp,rfl⟩:=hE
    letI : Fact p.Prime := ⟨hp⟩
    exact quartic_moment (k:=2) (by decide) hm (optimal_box hp) χ hc
  obtain ⟨C,hC,h⟩ := burgess_from_moment (r:=2) (by decide) E family hε
  refine ⟨C,hC,?_⟩
  intro p hp _ χ hc H N
  letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ht:=h (p^2) (by have := hp.two_le;nlinarith) ⟨p,hp,rfl⟩ χ hc H N
  have ha : alpha 2=(1/2:ℝ) := by norm_num [alpha]
  have eg : ((((p^2)^2:ℕ):ℝ))^(3/16+ε)=((p^2:ℕ):ℝ)^(gamma 2 ε) := by
    rw [Nat.cast_pow,←Real.rpow_two ((p^2:ℕ):ℝ),←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;norm_num [gamma];ring
  rw [eg,←ha];exact ht

/-- Raw frozen sequence interface, N,H unrestricted; powers are Darboux/Lean
real powers on the original modulus p^4, not on its square root. -/
theorem raw_fourth {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (p N H:ℕ) (χ:ℕ→ℂ), p.Prime →
    χ 1=1 → (∀ n,¬n.Coprime (p^4) → χ n=0) →
    (∀ a b,χ (a*b)=χ a*χ b) → (∀ n,χ (n+p^4)=χ n) →
    (∀ d:ℕ,1≤d → d<p^4 → d∣p^4 →
      ∃ a b:ℕ,a.Coprime (p^4) ∧ b.Coprime (p^4) ∧ a%d=b%d ∧ χ a≠χ b) →
    ‖∑ n∈Icc (N+1) (N+H),χ n‖≤C*(H:ℝ)^(1/2:ℝ)*((p^4:ℕ):ℝ)^(3/16+ε) := by
  obtain ⟨C,hC,h⟩:=prime_fourth hε
  refine ⟨C,hC,?_⟩
  intro p N H χ hp h₁ h₀ hm hP hpr
  have eq : p^4=(p^2)^2 := by ring
  rw [eq] at h₀ hP hpr ⊢
  letI : NeZero ((p^2)^2) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  let ψ:=ofPeriodic χ h₁ (q:=(p^2)^2) h₀ hm hP
  have hc : ψ.IsPrimitive := ofPeriodic_primitive χ h₁ h₀ hm hP hpr
  have ht:=h p hp ψ hc H ((N+1:ℕ):ZMod ((p^2)^2))
  have hI : Icc (N+1) (N+H)=Ico (N+1) (N+H+1) := by ext n;simp only [mem_Icc,mem_Ico];omega
  rw [hI,sum_Ico_eq_sum_range,show N+H+1-(N+1)=H by omega]
  apply le_trans (le_of_eq ?_) ht
  congr 1;unfold win;apply sum_congr rfl;intro i _
  rw [←Nat.cast_add]
  exact (ofPeriodic_apply χ h₁ h₀ hm hP _).symm
end
end PetrowYoungFourth
#print axioms PetrowYoungFourth.raw_fourth