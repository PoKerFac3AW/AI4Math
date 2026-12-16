import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option warningAsError true

theorem relay_p1157_density_reduction (n s e : ℕ) (ε : ℝ)
    (hs : 0 < s) (hsn : s ≤ n) (hε : 0 < ε)
    (hpressed : ε * (n : ℝ) * (s : ℝ) ≤ (e : ℝ))
    (hcharge : 3 * e ≤ s.choose 2) :
    6 * ε * n + 1 ≤ (s : ℝ) ∧ ε * (s : ℝ)^2 ≤ (e : ℝ) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hhalf : 2 * s.choose 2 ≤ s * (s-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact Nat.div_mul_le_self _ _
  have hchargeR : 3 * (e : ℝ) ≤ (s.choose 2 : ℝ) := by exact_mod_cast hcharge
  have hhalfR : 2 * (s.choose 2 : ℝ) ≤ (s : ℝ)*((s : ℝ)-1) := by
    have hcast : (2 : ℝ) * (s.choose 2 : ℝ) ≤ (s : ℝ)*((s-1 : ℕ) : ℝ) := by
      exact_mod_cast hhalf
    simpa only [Nat.cast_sub (Nat.succ_le_of_lt hs), Nat.cast_one] using hcast
  constructor
  · have hmul : (6 * ε * (n : ℝ)) * (s : ℝ) ≤ ((s : ℝ)-1) * (s : ℝ) := by
      nlinarith only [hpressed, hchargeR, hhalfR]
    have h := le_of_mul_le_mul_right hmul hsR
    linarith only [h]
  · calc
      ε * (s : ℝ)^2 = ε * (s : ℝ) * (s : ℝ) := by ring
      _ ≤ ε * (n : ℝ) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR hε.le) hsR.le
      _ ≤ _ := hpressed

#print axioms relay_p1157_density_reduction
theorem relay_p1157_expansion_density {n : ℕ} (H : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (ε : ℝ) (hε : 0 < ε) (hs : S.Nonempty)
    (htriple : ∀ e ∈ H, e.card = 3)
    (hcharge : 3 * (H.filter (· ⊆ S)).card ≤ S.card.choose 2)
    (hpress : ε * (n : ℝ) * (S.card : ℝ) ≤
      ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e S)).card : ℝ)) :
    6 * ε * n + 1 ≤ (S.card : ℝ) ∧
      ε * (S.card : ℝ)^2 ≤ ((H.filter (· ⊆ S)).card : ℝ) := by
  classical
  have heq : (H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e S)) =
      H.filter (· ⊆ S) := by
    ext e
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    intro hd
    have he : e.Nonempty := Finset.card_pos.mp (by rw [htriple e h.1]; decide)
    obtain ⟨v, hv⟩ := he
    exact (Finset.disjoint_left.mp hd hv) (h.2 hv)
  rw [heq] at hpress
  exact relay_p1157_density_reduction n S.card _ ε
    (Finset.card_pos.mpr hs) (by simpa using Finset.card_le_univ S) hε hpress hcharge

#print axioms relay_p1157_expansion_density
