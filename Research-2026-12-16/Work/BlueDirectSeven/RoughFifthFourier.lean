import RoughFifthMangoldt
import Mathlib.Analysis.Fourier.ZMod

open Finset

namespace RoughFifthSwitch

private theorem row_product_le {N a w : ℕ} (ha : 0 < a)
    (hw : w ∈ rowIntegers N a) : a*w ≤ N := by
  have h3 : 0 < 3*a := Nat.mul_pos (by decide) ha
  have hhi := (Nat.le_div_iff_mul_le h3).mp (mem_Icc.mp hw).2
  rw [Nat.mul_comm w, Nat.mul_assoc] at hhi
  omega

private theorem pair_mul_pos {N : ℕ} {cut : ℕ → ℕ → Prop} {uv : ℕ × ℕ}
    (h : uv ∈ switchPairs N cut) : 0 < uv.1*uv.2 := by
  classical
  obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp h).1
  exact Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos

private theorem addChar_sum (q : ℕ) [NeZero q] (z : ZMod q) :
    (∑ k : ZMod q, ZMod.stdAddChar (z*k)) = if z = 0 then (q : ℂ) else 0 := by
  split_ifs with hz
  · simp [hz, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)

noncomputable def productFourier (N q : ℕ) [NeZero q] (cut : ℕ → ℕ → Prop)
    (k : ZMod q) : ℂ :=
  ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
    (normalizedMangoldt w : ℂ) * ZMod.stdAddChar ((↑(uv.1*uv.2*w) : ZMod q)*k)

noncomputable def primeFourier (N q : ℕ) [NeZero q] (k : ZMod q) : ℂ :=
  ∑ p ∈ range (N+1), (normalizedMangoldt p : ℂ) * ZMod.stdAddChar ((p : ZMod q)*k)

/-- The integer equality underlying the switching sum is recovered from
additive orthogonality, with the modulus chosen so that no wraparound
can occur on the two summation domains. -/
theorem weightedBox_fourier (N q : ℕ) [NeZero q] (cut : ℕ → ℕ → Prop)
    (hq : 2*N < q) :
    (weightedBox N cut : ℂ) = (q : ℂ)⁻¹ *
      ∑ k : ZMod q, productFourier N q cut k * primeFourier N q k *
        ZMod.stdAddChar (-(N : ZMod q)*k) := by
  classical
  let S := switchPairs N cut
  let W := fun uv : ℕ × ℕ => rowIntegers N (uv.1*uv.2)
  let P := range (N+1)
  let ν := fun n : ℕ => (normalizedMangoldt n : ℂ)
  let F := fun (uv : ℕ × ℕ) (w p : ℕ) (k : ZMod q) =>
    ν w * ν p * ZMod.stdAddChar (((↑(uv.1*uv.2*w) : ZMod q) + (p : ZMod q) - (N : ZMod q))*k)
  have hexpand (k : ZMod q) :
      productFourier N q cut k * primeFourier N q k * ZMod.stdAddChar (-(N : ZMod q)*k) =
        ∑ uv ∈ S, ∑ w ∈ W uv, ∑ p ∈ P, F uv w p k := by
    unfold productFourier primeFourier
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro uv _
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro w _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro p _
    dsimp only [F, ν]
    rw [show ((↑(uv.1*uv.2*w) : ZMod q) + (p : ZMod q) - (N : ZMod q))*k =
        (↑(uv.1*uv.2*w) : ZMod q) * k + (p : ZMod q) * k + (-(N : ZMod q))*k by ring]
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hpair (uv : ℕ × ℕ) (huv : uv ∈ S) (w : ℕ) (hw : w ∈ W uv) :
      (∑ p ∈ P, ∑ k : ZMod q, F uv w p k) =
        ν w * ν (N-uv.1*uv.2*w) * (q : ℂ) := by
    have ha := row_product_le (pair_mul_pos huv) hw
    have horth (p : ℕ) (hp : p ∈ P) :
        (∑ k : ZMod q, F uv w p k) =
          if p = N-uv.1*uv.2*w then ν w * ν p * (q : ℂ) else 0 := by
      have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp)
      have hz : ((↑(uv.1*uv.2*w) : ZMod q) + (p : ZMod q) - (N : ZMod q)) = 0 ↔
          p = N-uv.1*uv.2*w := by
        rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
        have hsmall : uv.1*uv.2*w + p < q := by omega
        rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (show N < q by omega)]
        omega
      dsimp only [F]
      rw [← mul_sum, addChar_sum]
      simp only [mul_ite, hz, mul_zero]
    let p₀ := N-uv.1*uv.2*w
    have hp₀ : p₀ ∈ P := mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
    rw [sum_eq_single p₀]
    · rw [horth p₀ hp₀, ite_eq_left rfl]
    · intro p hp hpne
      rw [horth p hp, ite_eq_right hpne]
    · exact fun h => (h hp₀).elim
  symm
  calc
    _ = (q : ℂ)⁻¹ * ∑ k : ZMod q, ∑ uv ∈ S, ∑ w ∈ W uv, ∑ p ∈ P, F uv w p k := by
      exact congrArg ((q : ℂ)⁻¹ * ·) (sum_congr rfl (fun k _ => hexpand k))
    _ = (q : ℂ)⁻¹ * ∑ uv ∈ S, ∑ w ∈ W uv, ∑ p ∈ P, ∑ k : ZMod q, F uv w p k := by
      congr 1
      rw [sum_comm]
      refine sum_congr rfl (fun uv _ => ?_)
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = (q : ℂ)⁻¹ * ∑ uv ∈ S, ∑ w ∈ W uv, ν w * ν (N-uv.1*uv.2*w) * (q : ℂ) := by
      exact congrArg ((q : ℂ)⁻¹ * ·)
        (sum_congr rfl (fun uv huv => sum_congr rfl (fun w hw => hpair uv huv w hw)))
    _ = (q : ℂ)⁻¹ * ((∑ uv ∈ S, ∑ w ∈ W uv, ν w * ν (N-uv.1*uv.2*w)) * (q : ℂ)) := by
      congr 1
      rw [sum_mul]
      apply sum_congr rfl
      intro uv _
      rw [sum_mul]
    _ = ∑ uv ∈ S, ∑ w ∈ W uv, ν w * ν (N-uv.1*uv.2*w) := by
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      rw [mul_comm _ (q : ℂ), ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    _ = _ := by simp only [weightedBox, ν, S, W, Complex.ofReal_sum, Complex.ofReal_mul]

#print axioms weightedBox_fourier

end RoughFifthSwitch
