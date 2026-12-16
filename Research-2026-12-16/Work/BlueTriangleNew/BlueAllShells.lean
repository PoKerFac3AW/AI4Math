import BlueExact
open BlueExact MeasureTheory
namespace BlueAllShells

theorem range_gain (h y z γ σ : ℝ) (hσ : 0 < σ)
    (hy : y + σ ≤ max (1/3) (1/2-h)) (hz : z ≤ y) (hl : γ ≤ z) :
    let u := (1-y)/2 - σ/4
    let w := min h (z/2)
    z + σ/2 ≤ 1-2*u ∧
    w + (1-z) ≤ 1-γ/2 ∧
    w + (1-u/2) ≤ 1-3*σ/8 ∧
    w + (1/2+z) ≤ 1-σ := by
  dsimp
  have a := min_le_left h (z/2)
  have b := min_le_right h (z/2)
  rcases le_max_iff.mp hy with e | e
  · exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith,by linarith,by linarith⟩

noncomputable section
def packetB (N : ℕ) (w : ℝ → ℕ → ℂ) (h : ℝ → ℂ) (x y : ℕ → ℝ) :=
  ∫ m, h m * wave N w x m * wave N w y m

theorem remove_first (N U V : ℕ) (w : ℝ → ℕ → ℂ) (h : ℝ → ℂ)
    (ht : Integrable (fun m => h m * wave N w (second U V) m ^ 2))
    (hx : Integrable (fun m => h m * wave N w f m * wave N w (first U V) m))
    (hi : Integrable (fun m => h m * wave N w (first U V) m * wave N w (first U V) m))
    (X Y : ℝ)
    (bx : ‖packetB N w h f (first U V)‖ ≤ X)
    (bi : ‖packetB N w h (first U V) (first U V)‖ ≤ Y) :
    ‖packetB N w h f f - packetB N w h (second U V) (second U V)‖ ≤ 2*X+Y := by
  have eq : (fun m => h m * (2 * wave N w f m * wave N w (first U V) m -
        wave N w (first U V) m ^ 2)) =
        fun m => (2:ℂ) * (h m * wave N w f m * wave N w (first U V) m) -
        h m * wave N w (first U V) m * wave N w (first U V) m := by
    funext m
    ring
  have hr := (hx.const_mul (2:ℂ)).sub hi
  have e := BlueExact.packet N U V w h ht (by rw [eq]; exact hr)
  rw [eq, integral_sub (hx.const_mul (2:ℂ)) hi, integral_const_mul] at e
  have g : packetB N w h f f - packetB N w h (second U V) (second U V) =
      2 * packetB N w h f (first U V) - packetB N w h (first U V) (first U V) := by
    unfold packetB
    simp only [pow_two, ← mul_assoc] at e
    exact sub_eq_iff_eq_add'.mpr e
  rw [g]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left bx (by norm_num)) bi
end
end BlueAllShells
#print axioms BlueAllShells.range_gain
#print axioms BlueAllShells.remove_first
