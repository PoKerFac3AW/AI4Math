import PetrowYoungBlueLocal
import PetrowYoungBlueHigher
open Finset Polynomial PetrowYoungLocal
open scoped Classical
namespace PetrowYoungStationary
noncomputable section
lemma unit_red_iff {m:ℕ} [NeZero m] [NeZero (m^2)] (y:ZMod (m^2)) :
    IsUnit (red m y) ↔ IsUnit y := by
  rw [←ZMod.natCast_zmod_val y,map_natCast,ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by decide:0<2)]

/-- Nonstationarity is tested modulo the full m, not just modulo rad(m). -/
theorem vanish_of_W {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (F G:(ZMod (m^2))[X])
    (b:ZMod (m^2)) (hu:IsUnit (F.eval b)) (hv:IsUnit (G.eval b))
    (hW : red m (F.derivative.eval b*G.eval b-F.eval b*G.derivative.eval b) ≠ 0) :
    (∑ x:ZMod (m^2), if (m:ZMod (m^2))*x=(m:ZMod (m^2))*b then
      χ (F.eval x) / χ (G.eval x) else 0)=0 := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  let f := F.derivative.eval b*(↑u⁻¹:ZMod (m^2))
  let g := G.derivative.eval b*(↑v⁻¹:ZMod (m^2))
  have hF : f*F.eval b=F.derivative.eval b := by simp [f,←hu,mul_assoc]
  have hG : g*G.eval b=G.derivative.eval b := by simp [g,←hv,mul_assoc]
  have hWr : F.derivative.eval b*G.eval b-F.eval b*G.derivative.eval b =
      (f-g)*(F.eval b*G.eval b) := by rw [←hF,←hG];ring
  apply balanced_noncancel_phase m hm χ hc F G b f g (by rw [mul_assoc,hF]) (by rw [mul_assoc,hG])
  intro h
  have hd := (PetrowYoungHigher.square_kernel_faithful (by omega) χ hc (f-g)).mp h
  have hz : red m (f-g)=0 := by
    rw [←ZMod.natCast_zmod_val (f-g),map_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hd
  apply hW
  rw [hWr,map_mul,hz,zero_mul]

/-- For arbitrary m², the complete balanced correlation is concentrated on
roots modulo m of the *bare Wronskian*. Non-units contribute zero throughout
their own fiber.  Unlike a finite field degree bound, this also controls
multiple roots by keeping their true number of lifts. -/
theorem complete_square_root_budget {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (F G:(ZMod (m^2))[X]) :
    ‖∑ x:ZMod (m^2), χ (F.eval x)/χ (G.eval x)‖ ≤
      ((univ.filter fun b:ZMod m => ((F.derivative*G-F*G.derivative).map (red m)).eval b=0).card:ℝ)*m := by
  classical
  let W := (F.derivative*G-F*G.derivative).map (red m)
  let f (x:ZMod (m^2)) := χ (F.eval x)/χ (G.eval x)
  let J (b:ZMod m) := univ.filter (fun x : ZMod (m^2) => red m x = b)
  let S (b:ZMod m) := ∑ x ∈ J b, f x
  let B := univ.filter fun b:ZMod m => W.eval b=0
  have hsplit : ∑ b:ZMod m, S b = ∑ x, f x := sum_fiberwise _ _ _
  have hcancel b (hb:W.eval b≠0) : S b=0 := by
    let u : ZMod (m^2) := b.val
    have hu : red m u=b := by change red m (b.val:ZMod (m^2))=b;rw [map_natCast,ZMod.natCast_zmod_val]
    have same (P:(ZMod (m^2))[X]) (x:ZMod (m^2)) (hx:x∈J b) : IsUnit (P.eval x) ↔ IsUnit (P.eval u) := by
      rw [←unit_red_iff (P.eval x),←unit_red_iff (P.eval u)]
      rw [←Polynomial.eval_map_apply,←Polynomial.eval_map_apply,(mem_filter.mp hx).2,hu]
    by_cases hF : IsUnit (F.eval u)
    · by_cases hG : IsUnit (G.eval u)
      · have hv := vanish_of_W hm χ hc F G u hF hG (by
          rw [←hu] at hb
          simpa only [W,Polynomial.eval_map_apply,Polynomial.eval_sub,Polynomial.eval_mul] using hb)
        unfold S J f
        rw [sum_filter]
        simp_rw [←hu,red_eq_iff_mul_eq]
        exact hv
      · apply sum_eq_zero;intro x hx
        simp [f,χ.map_nonunit (fun h => hG ((same G x hx).mp h))]
    · apply sum_eq_zero;intro x hx
      simp [f,χ.map_nonunit (fun h => hF ((same F x hx).mp h))]
  have hm' (b) : ‖S b‖≤(m:ℝ) := by
    calc
      _ ≤ ∑ x∈J b, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x∈J b, (1:ℝ) := sum_le_sum fun x _ => balanced_norm_le_one χ _ _
      _ = ((J b).card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_fiber_le b
  have hcut : ∑ b∈B,S b=∑ b:ZMod m,S b := sum_subset (filter_subset ..) <| by
    intro b _ hb
    exact hcancel b (by simpa only [B,mem_filter,mem_univ,true_and] using hb)
  change ‖∑ x, f x‖ ≤ (B.card:ℝ)*m
  rw [←hsplit,←hcut]
  calc
    _ ≤ ∑ b∈B, ‖S b‖ := norm_sum_le _ _
    _ ≤ ∑ _b∈B, (m:ℝ) := sum_le_sum fun b _ => hm' b
    _ = _ := by simp
end
end PetrowYoungStationary
#print axioms PetrowYoungStationary.complete_square_root_budget

