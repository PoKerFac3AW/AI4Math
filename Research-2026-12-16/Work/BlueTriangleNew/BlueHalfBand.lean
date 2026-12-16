import BlueHalfBox
open Finset PowerSeries
open BlueCenteredPhysical (z0 smooth)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1300000

lemma smoothed (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k n a : ℕ, n ≤ 2^k → a ≤ k → (2:ℝ)^a ≤ ((k:ℝ)+1)^2 →
      |tri n z0 - pair 1 (2^a) n| ≤ C*(2:ℝ)^k*((k:ℝ)+1)^2 := by
  obtain ⟨A,ha,h⟩ := short_smooth rh
  refine ⟨2*A,by positivity,?_⟩
  intro k n a hn hka hka'
  let P := F*F*g 1
  let Q := P * box (2^a)
  let C := A*(2:ℝ)^k*((k:ℝ)+1)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hb (i : ℕ) (hi : i ≤ n) : |coeff i P - coeff i Q| ≤ C := by
    have he : coeff i P = tri i z0 := (tri_eq i).symm
    rw [he, show coeff i Q = smooth z0 i (2^a) / (((2^a:ℕ):ℝ)) from smooth_box _ _,
      Nat.cast_pow,Nat.cast_ofNat]
    exact h k i a (hi.trans hn) hka hka'
  rw [tri_eq,pair_coeff]
  change |coeff n P - coeff n (Q * box (2^a))| ≤ _
  refine (abs_sub_le _ (coeff n Q) _).trans ?_
  refine (add_le_add (hb n le_rfl) (contraction (2^a) n P Q C hc hb)).trans ?_
  unfold C
  exact le_of_eq (by ring)

theorem band (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k n a : ℕ, n ≤ 2^k → a ≤ k → (2:ℝ)^a ≤ ((k:ℝ)+1)^2 →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1-r)*(2:ℝ)^k ≤ ((k:ℝ)+1)^2 →
      |tri n z0 - pair r (2^a) n| ≤ C*(2:ℝ)^k*((k:ℝ)+1)^2 := by
  obtain ⟨A,ha,h⟩ := smoothed rh
  obtain ⟨B,hb,e⟩ := rh_damp rh
  refine ⟨A+2*B,by positivity,?_⟩
  intro k n a hn hka hka' r h0 h1 hr
  let Q := 2*B*(2:ℝ)^k*((k:ℝ)+1)^2
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hp (i : ℕ) (hi : i ≤ n) :
      |coeff i (F*F*g 1) - coeff i (F*F*g r)| ≤ Q := by
    have hu := e i r h0 h1
    rw [tri_eq,mirror_eq] at hu
    refine hu.trans ?_
    have hi' : (i:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (hi.trans hn)
    calc
      _ ≤ 2*(1-r)*(B*((2:ℝ)^k)^2) := by gcongr
      _ = 2*B*(2:ℝ)^k*((1-r)*(2:ℝ)^k) := by ring
      _ ≤ Q := mul_le_mul_of_nonneg_left hr (by positivity)
  refine (abs_sub_le _ (pair 1 (2^a) n) _).trans ?_
  rw [pair_coeff r,pair_coeff 1]
  have hs := h k n a hn hka hka'
  rw [pair_coeff] at hs
  refine (add_le_add hs (contraction (2^a) n _ _ Q hq
    (fun i hi => contraction (2^a) i _ _ Q hq (fun j hj => hp j (hj.trans hi))))).trans ?_
  unfold Q
  exact le_of_eq (by ring)
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.band
