import PetrowYoungBlueQuartic
import PetrowYoungBlueCompositeAverage
open Finset PetrowYoungFourth PetrowYoungMoment PetrowYoungParameters
open scoped Classical
namespace PetrowYoungFourth
noncomputable section
set_option maxHeartbeats 750000
theorem quartic_moment {p k B:ℕ} [Fact p.Prime] [NeZero (p^k)] [NeZero ((p^k)^2)]
    (hk:0<k) (hm:1<p^k) (hB:B≤p) (χ:DirichletCharacter ℂ ((p^k)^2)) (hc:χ.IsPrimitive) :
    (∑ x:ZMod ((p^k)^2), ‖∑ j:Fin B,χ (x-shift (p:=p^k) j)‖^(2*2))≤
      (((p^k)*(2*2)*2^(2*2)*(p^k).divisors.card^(4*2)*B^(2*2)+
        2^(2*2)*B^2*(p^k)^2:ℕ):ℝ) := by
  classical
  let m:=p^k
  have τ1:1≤m.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(show m≠0 by dsimp [m];omega)⟩⟩
  have hτ:1≤m.divisors.card^8 := Nat.one_le_pow _ _ τ1
  have hd : ((4*m*B^4+16*B^2*m^2:ℕ):ℝ) ≤
        (((p^k)*(2*2)*2^(2*2)*(p^k).divisors.card^(4*2)*B^(2*2)+2^(2*2)*B^2*(p^k)^2:ℕ):ℝ) := by
    exact_mod_cast (show 4*m*B^4+16*B^2*m^2≤m*4*16*m.divisors.card^8*B^4+16*B^2*m^2 by
      have h : m*4*16*1≤m*4*16*m.divisors.card^8:=Nat.mul_le_mul_left _ hτ
      have h':4*m≤m*4*16*m.divisors.card^8 := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h') _)
  apply (moment_le_corr χ).trans <| le_trans _ hd
  by_cases hp:p=2
  · have b2:B≤2 := hp ▸ hB
    calc
      _ ≤ ∑ _v:Positions 2→Fin B,(m:ℝ)^2 := sum_le_sum fun v _=>trivial_est χ v
      _ = ((B^4*m^2:ℕ):ℝ) := by simp [Positions]
      _ ≤ _ := by
        exact_mod_cast (show B^4*m^2≤4*m*B^4+16*B^2*m^2 by
          have hb:B^4≤16*B^2 := by interval_cases B <;> decide
          exact (Nat.mul_le_mul_right _ hb).trans (Nat.le_add_left ..))
  · have h2:(2:ZMod p)≠0 := by
      change ((2:ℕ):ZMod p)≠0;rw [ne_eq,ZMod.natCast_eq_zero_iff]
      intro hd
      have hpl:=Nat.le_of_dvd (by decide:0<2) hd
      have := (Fact.out:p.Prime).two_le;omega
    let E:=(univ:Finset (Positions 2→Fin B)).filter exceptional
    have he : (∑ v:Positions 2→Fin B, if exceptional v then (m:ℝ)^2 else 0)=E.card*(m:ℝ)^2 := by
      rw [←sum_filter];simp [E]
    have hcard : (E.card:ℝ) ≤ 16*(B:ℝ)^2 := by exact_mod_cast exceptional_count 2 B (by decide)
    calc
      _ ≤ ∑ v:Positions 2→Fin B,(4*(m:ℝ)+(if exceptional v then (m:ℝ)^2 else 0)) := by
        apply sum_le_sum;intro v _
        by_cases hv:exceptional v
        · rw [if_pos hv];exact (trivial_est χ v).trans (le_add_of_nonneg_left (by positivity))
        · rw [if_neg hv,add_zero];exact lifted_quartic hk hm h2 hB χ hc v hv
      _ = (B:ℝ)^4*(4*m)+(E.card:ℝ)*(m:ℝ)^2 := by rw [sum_add_distrib,he];simp [Positions]
      _ ≤ _ := by
        push_cast
        have hh := mul_le_mul_of_nonneg_right hcard (sq_nonneg (m:ℝ))
        nlinarith only [hh]
end
end PetrowYoungFourth
#print axioms PetrowYoungFourth.quartic_moment