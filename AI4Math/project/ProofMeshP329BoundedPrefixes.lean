import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.KonigLemma
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PM329

def Sidon (S : Finset ℕ) : Prop :=
  ∀ i₁ ∈ (S : Set ℕ), ∀ j₁ ∈ (S : Set ℕ),
    ∀ i₂ ∈ (S : Set ℕ), ∀ j₂ ∈ (S : Set ℕ),
      i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

def GoodAt (k : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  k ≤ n ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧
    (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 * (n : ℝ) ≤ (S.card : ℝ) ^ 2

def Chain : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k, B k ⊆ B (k + 1)) ∧ (∀ k, Sidon (B k)) ∧ (∀ k, ∃ n, GoodAt k (B k) n)

def LargeFiniteSidon : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ M : ℕ, ∃ S : Finset ℕ, ∃ n : ℕ,
    M ≤ n ∧ Sidon S ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧
      c ^ 2 * (n : ℝ) ≤ (S.card : ℝ) ^ 2

def BoundedPrefixes (U : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ B : Fin (m + 1) → Finset ℕ,
    (∀ i j, i ≤ j → B i ⊆ B j) ∧
    ∀ i, Sidon (B i) ∧ ∃ n ≤ U i, GoodAt i (B i) n

private def Window (u : ℕ) := {S : Finset ℕ // S ∈ (Finset.range (u + 1)).powerset}

private theorem windowFinite (u : ℕ) : Finite (Window u) := by
  unfold Window
  exact Set.Finite.to_subtype (Finset.finite_toSet _)

private def Prefix (U : ℕ → ℕ) (m : ℕ) :=
  {B : (i : Fin (m + 1)) → Window (U i) //
    (∀ i j, i ≤ j → (B i).1 ⊆ (B j).1) ∧
    ∀ i, Sidon (B i).1 ∧ ∃ n ≤ U i, GoodAt i (B i).1 n}

private theorem prefixFinite (U : ℕ → ℕ) (m : ℕ) : Finite (Prefix U m) := by
  let (u : ℕ) : Finite (Window u) := windowFinite u
  unfold Prefix
  infer_instance

private def restrictPrefix {U : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) (p : Prefix U j) : Prefix U i :=
  ⟨fun k => p.1 (k.castLE (by omega)),
    fun _ _ hkl => p.2.1 _ _ hkl, fun k => p.2.2 (k.castLE (by omega))⟩

/-- The exact nested Sidon conclusion is equivalent to uniformly bounded finite prefixes. -/
theorem chain_iff_bounded_prefixes : Chain ↔ ∃ U, BoundedPrefixes U := by
  constructor
  · rintro ⟨B, hB, hs, hg⟩
    choose U hU using hg
    have hmono : Monotone B := monotone_nat_of_le_succ hB
    refine ⟨U, fun m => ⟨fun i => B i, fun i j hij => hmono hij, ?_⟩⟩
    intro i
    exact ⟨hs i, U i, le_rfl, hU i⟩
  · rintro ⟨U, hU⟩
    let (m : ℕ) : Finite (Prefix U m) := prefixFinite U m
    let (m : ℕ) : Nonempty (Prefix U m) := by
      obtain ⟨B, hB, hgood⟩ := hU m
      let W (i : Fin (m + 1)) : Window (U i) := ⟨B i, by
        apply Finset.mem_powerset.mpr
        intro x hx
        obtain ⟨_, n, hn, hg⟩ := hgood i
        exact Finset.mem_range.mpr (by have := (hg.2.1 x hx).2; omega)⟩
      exact ⟨⟨W, hB, hgood⟩⟩
    obtain ⟨p, hp⟩ := exists_seq_forall_proj_of_forall_finite
      (α := Prefix U) (fun {_ _} h => restrictPrefix h)
      (by intro i a; apply Subtype.ext; funext k; congr 1)
      (by intro i j k hij hjk a; apply Subtype.ext; funext t; congr 1)
      (fun _ _ => Set.toFinite _)
    let B (k : ℕ) := ((p k).1 (Fin.last k)).1
    refine ⟨B, ?_, fun k => ((p k).2.2 (Fin.last k)).1, ?_⟩
    · intro k
      let t : Fin (k + 1 + 1) := (Fin.last k).castSucc
      have he : ((p (k + 1)).1 t).1 = B k := by
        have hrestrict := hp (Nat.le_add_right k 1)
        exact congrArg (fun q : Prefix U k => (q.1 (Fin.last k)).1) hrestrict
      rw [← he]
      exact (p (k + 1)).2.1 t (Fin.last (k + 1)) (by exact Nat.le_succ k)
    · intro k
      obtain ⟨n, _, hn⟩ := ((p k).2.2 (Fin.last k)).2
      exact ⟨n, hn⟩

def BoundedWindows (U : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ S : Finset ℕ, Sidon S ∧
    ∀ k ≤ m, ∃ n ≤ U k, GoodAt k (S.filter fun x => x ≤ n) n

private theorem Sidon.mono {S T : Finset ℕ} (h : Sidon S) (hTS : T ⊆ S) : Sidon T := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ he
  exact h i₁ (hTS hi₁) j₁ (hTS hj₁) i₂ (hTS hi₂) j₂ (hTS hj₂) he

private theorem GoodAt.mono_set {k n : ℕ} {S T : Finset ℕ}
    (h : GoodAt k S n) (hST : S ⊆ T) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≤ n) : GoodAt k T n := by
  refine ⟨h.1, hT, h.2.2.trans ?_⟩
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hST
  gcongr

private theorem GoodAt.antitone_stage {i j n : ℕ} {S : Finset ℕ} (hij : i ≤ j)
    (h : GoodAt j S n) : GoodAt i S n := by
  refine ⟨hij.trans h.1, h.2.1, le_trans ?_ h.2.2⟩
  push_cast
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hf : ((i : ℝ) + 1) / ((i : ℝ) + 2) ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  gcongr

/-- At each horizon one Sidon set suffices if its density cutoffs are uniformly bounded. -/
theorem chain_iff_bounded_windows : Chain ↔ ∃ U, BoundedWindows U := by
  constructor
  · rintro ⟨B, hB, hs, hg⟩
    choose U hU using hg
    have hmono : Monotone B := monotone_nat_of_le_succ hB
    refine ⟨U, fun m => ⟨B m, hs m, ?_⟩⟩
    intro k hkm
    refine ⟨U k, le_rfl, (hU k).mono_set ?_ ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨hmono hkm hx, ((hU k).2.1 x hx).2⟩
    · intro x hx
      obtain ⟨hxB, hxn⟩ := Finset.mem_filter.mp hx
      exact ⟨((hU m).2.1 x hxB).1, hxn⟩
  · rintro ⟨U, hU⟩
    apply chain_iff_bounded_prefixes.mpr
    let index : ℕ → ℕ := Nat.rec 0 (fun _ j => max (j + 1) (U j + 1))
    have hstep (k : ℕ) : index k < index (k + 1) := by
      change index k < max (index k + 1) (U (index k) + 1)
      omega
    have hsep (k : ℕ) : U (index k) < index (k + 1) := by
      change U (index k) < max (index k + 1) (U (index k) + 1)
      omega
    have hmono : StrictMono index := strictMono_nat_of_lt_succ hstep
    have hindex (k : ℕ) : k ≤ index k := hmono.id_le k
    refine ⟨U ∘ index, ?_⟩
    intro m
    obtain ⟨S, hs, hwindow⟩ := hU (index m)
    have hex (i : Fin (m + 1)) : ∃ n ≤ U (index i),
        GoodAt (index i) (S.filter fun x => x ≤ n) n :=
      hwindow (index i) (hmono.monotone (by omega))
    choose n hn hg using hex
    let B (i : Fin (m + 1)) := S.filter fun x => x ≤ n i
    refine ⟨B, ?_, fun i => ⟨hs.mono (Finset.filter_subset _ _), n i, hn i,
      (hg i).antitone_stage (hindex i)⟩⟩
    intro i j hij
    have hnij : n i ≤ n j := by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      have hi' : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
      exact (hn i).trans ((hsep i).le.trans ((hmono.monotone hi').trans (hg j).1))
    intro x hx
    obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, hxi.trans hnij⟩

/-- The frozen implication reduces to the same finite inputs supplying bounded windows. -/
theorem frozen_iff_bounded_window_implication :
    (LargeFiniteSidon → Chain) ↔ (LargeFiniteSidon → ∃ U, BoundedWindows U) := by
  exact imp_congr_right (fun _ => chain_iff_bounded_windows)

#print axioms chain_iff_bounded_prefixes
#print axioms chain_iff_bounded_windows
#print axioms frozen_iff_bounded_window_implication

end PM329
