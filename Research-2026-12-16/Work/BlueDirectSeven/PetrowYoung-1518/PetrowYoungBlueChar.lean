import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic

/-! Descent and public-interface bridge for the Petrow–Young frozen character hypotheses. -/
namespace PetrowYoungBlue
noncomputable section
open Complex

theorem period_mod {q : ℕ} (χ : ℕ → ℂ) (hper : ∀ n, χ (n+q) = χ n) (n : ℕ) :
    χ (n%q) = χ n := by
  have h (a k : ℕ) : χ (a + q*k) = χ a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  calc
    χ (n%q) = χ (n%q + q*(n/q)) := (h _ _).symm
    _ = χ n := by rw [Nat.mod_add_div]

def ofPeriodic {q : ℕ} [NeZero q] (χ : ℕ → ℂ)
    (hone : χ 1 = 1) (hvan : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hmul : ∀ m n : ℕ, χ (m*n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n+q) = χ n) : DirichletCharacter ℂ q where
  toFun := fun a => χ a.val
  map_one' := by rw [ZMod.val_one_eq_one_mod, period_mod χ hper, hone]
  map_mul' := fun a b => by rw [ZMod.val_mul, period_mod χ hper,hmul]
  map_nonunit' := fun a ha => hvan a.val (by
    intro hc
    apply ha
    simpa using (ZMod.isUnit_iff_coprime a.val q).2 hc)

theorem ofPeriodic_apply {q : ℕ} [NeZero q] (χ : ℕ → ℂ) (h₁ h₀ hmul hper) (n : ℕ) :
    ofPeriodic χ h₁ (q:=q) h₀ hmul hper (n : ZMod q) = χ n := by
  change χ (n : ZMod q).val = χ n
  rw [ZMod.val_natCast, period_mod χ hper]

theorem ofPeriodic_ne_one {q : ℕ} [NeZero q] (χ : ℕ → ℂ) (h₁ h₀ hmul hper)
    (hne : ∃ n : ℕ, n.Coprime q ∧ χ n ≠ 1) :
    ofPeriodic χ h₁ (q:=q) h₀ hmul hper ≠ 1 := by
  rintro h
  obtain ⟨n,hn,hn'⟩ := hne
  apply hn'
  rw [←ofPeriodic_apply χ h₁ (q:=q) h₀ hmul hper n,h]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn)

end
end PetrowYoungBlue
#print axioms PetrowYoungBlue.ofPeriodic_apply
#print axioms PetrowYoungBlue.ofPeriodic_ne_one

namespace PetrowYoungBlue
theorem ofPeriodic_primitive {q : ℕ} [NeZero q] (χ : ℕ → ℂ) (h₁ h₀ hmul hper)
    (hp : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
      ∃ a b : ℕ, a.Coprime q ∧ b.Coprime q ∧ a % d = b % d ∧ χ a ≠ χ b) :
    (ofPeriodic χ h₁ (q:=q) h₀ hmul hper).IsPrimitive := by
  let K := ofPeriodic χ h₁ (q:=q) h₀ hmul hper
  change K.conductor = q
  have hd := K.conductor_dvd_level
  by_contra hne
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) hd) hne
  obtain ⟨a,b,ha,hb,hab,hn⟩ := hp K.conductor (Nat.pos_of_ne_zero K.conductor_ne_zero) hlt hd
  obtain ⟨hd',ψ,hψ⟩ := K.factorsThrough_conductor
  have hchange (n : ℕ) (hn : n.Coprime q) : χ n = ψ (n : ZMod K.conductor) := by
    calc
      χ n = K (n : ZMod q) := (ofPeriodic_apply χ h₁ h₀ hmul hper n).symm
      _ = DirichletCharacter.changeLevel hd' ψ (n : ZMod q) := by
        exact congrArg (fun γ : DirichletCharacter ℂ q => γ (n : ZMod q)) hψ
      _ = ψ (n : ZMod K.conductor) := by
        have t := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd' (ZMod.unitOfCoprime n hn)
        simpa only [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd'] using t
  apply hn
  rw [hchange a ha,hchange b hb,(ZMod.natCast_eq_natCast_iff' _ _ _).2 hab]
end PetrowYoungBlue
#print axioms PetrowYoungBlue.ofPeriodic_primitive
