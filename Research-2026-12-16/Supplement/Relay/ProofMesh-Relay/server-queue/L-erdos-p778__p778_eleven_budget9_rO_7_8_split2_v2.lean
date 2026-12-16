/-
Task ID: L-erdos-p778
Node ID: p778_eleven_budget9_rO_7_8 (2-way fast split glue: rO = 8 + rO = 7)
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound)
-/

import Mathlib

namespace ProofMesh.Node_p778_eleven_budget9_rO_7_8

section

def ChildRO8 : Prop :=
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let S0 : Finset (Fin 11) := {7, 8, 9, 10};
  let O0 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6};
  let clique (G : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G;
  let cliqueEdges (S : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
    S.offDiag.image (fun p => Sym2.mk p.1 p.2);
  let pairEdges (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Finset (Sym2 (Fin 11)) :=
    P.biUnion (fun p => ({p.1, p.2} : Finset (Sym2 (Fin 11))));
  let validPairing (F : Finset (Sym2 (Fin 11)))
      (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Prop :=
    (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2);
  let alive (B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)))
      (Q : Finset (Fin 11)) : Prop :=
    (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q);
  let pot5 (F B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    ∑ Q ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 5).filter (fun Q => alive B P Q),
      2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card;
  let singleSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    ∃ P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)),
      validPairing F P ∧
      pot5 F B P < 1024 ∧
      (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024);
  let mixedPot (O : Finset (Fin 11)) (𝒜 : Finset (Finset (Fin 11)))
      (FO B : Finset (Sym2 (Fin 11))) (PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
        2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
    16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
        2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card);
  let boardSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    let O := Finset.univ \ S
    let FO := F ∩ cliqueEdges O
    ∃ (Pcross PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) (𝒜 : Finset (Finset (Fin 11))),
      𝒜 ⊆ O.powersetCard 4 ∧
      validPairing (F \ cliqueEdges O) Pcross ∧
      validPairing FO PO ∧
      (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
      mixedPot O 𝒜 FO B PO < 1024 ∧
      (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024);
  let safe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    singleSafe S red F B ∨ boardSafe S red F B;
  let guarded (S : Finset (Fin 11)) :=
    Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin 11)) → Finset (Sym2 (Fin 11)) → Prop)
      (fun red F B => safe S red F B ∨
        (cliqueEdges S ⊆ B ∧ ∀ U : Finset (Fin 11), U.card = 5 → ¬ clique (K \ B) U))
      (fun _ prev red F B => safe S red F B ∨
        (if red then ∀ e ∈ F, prev false (F.erase e) B
         else ∃ e ∈ F, prev true (F.erase e) (insert e B)));
  ∀ (F : Finset (Sym2 (Fin 11))),
    F ⊆ K → Disjoint F (cliqueEdges S0) →
    (K \ (F ∪ cliqueEdges S0)).card = 9 →
    ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card = 8 →
    guarded S0 F.card false F (cliqueEdges S0)

def ChildRO7 : Prop :=
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let S0 : Finset (Fin 11) := {7, 8, 9, 10};
  let O0 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6};
  let clique (G : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G;
  let cliqueEdges (S : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
    S.offDiag.image (fun p => Sym2.mk p.1 p.2);
  let pairEdges (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Finset (Sym2 (Fin 11)) :=
    P.biUnion (fun p => ({p.1, p.2} : Finset (Sym2 (Fin 11))));
  let validPairing (F : Finset (Sym2 (Fin 11)))
      (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Prop :=
    (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2);
  let alive (B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)))
      (Q : Finset (Fin 11)) : Prop :=
    (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q);
  let pot5 (F B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    ∑ Q ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 5).filter (fun Q => alive B P Q),
      2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card;
  let singleSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    ∃ P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)),
      validPairing F P ∧
      pot5 F B P < 1024 ∧
      (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024);
  let mixedPot (O : Finset (Fin 11)) (𝒜 : Finset (Finset (Fin 11)))
      (FO B : Finset (Sym2 (Fin 11))) (PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
        2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
    16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
        2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card);
  let boardSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    let O := Finset.univ \ S
    let FO := F ∩ cliqueEdges O
    ∃ (Pcross PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) (𝒜 : Finset (Finset (Fin 11))),
      𝒜 ⊆ O.powersetCard 4 ∧
      validPairing (F \ cliqueEdges O) Pcross ∧
      validPairing FO PO ∧
      (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
      mixedPot O 𝒜 FO B PO < 1024 ∧
      (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024);
  let safe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    singleSafe S red F B ∨ boardSafe S red F B;
  let guarded (S : Finset (Fin 11)) :=
    Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin 11)) → Finset (Sym2 (Fin 11)) → Prop)
      (fun red F B => safe S red F B ∨
        (cliqueEdges S ⊆ B ∧ ∀ U : Finset (Fin 11), U.card = 5 → ¬ clique (K \ B) U))
      (fun _ prev red F B => safe S red F B ∨
        (if red then ∀ e ∈ F, prev false (F.erase e) B
         else ∃ e ∈ F, prev true (F.erase e) (insert e B)));
  ∀ (F : Finset (Sym2 (Fin 11))),
    F ⊆ K → Disjoint F (cliqueEdges S0) →
    (K \ (F ∪ cliqueEdges S0)).card = 9 →
    ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card = 7 →
    guarded S0 F.card false F (cliqueEdges S0)

theorem goal_of_split2 (h8 : ChildRO8) (h7 : ChildRO7) : (
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let S0 : Finset (Fin 11) := {7, 8, 9, 10};
  let O0 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6};
  let clique (G : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G;
  let cliqueEdges (S : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
    S.offDiag.image (fun p => Sym2.mk p.1 p.2);
  let pairEdges (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Finset (Sym2 (Fin 11)) :=
    P.biUnion (fun p => ({p.1, p.2} : Finset (Sym2 (Fin 11))));
  let validPairing (F : Finset (Sym2 (Fin 11)))
      (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Prop :=
    (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2);
  let alive (B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)))
      (Q : Finset (Fin 11)) : Prop :=
    (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q);
  let pot5 (F B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    ∑ Q ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 5).filter (fun Q => alive B P Q),
      2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card;
  let singleSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    ∃ P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)),
      validPairing F P ∧
      pot5 F B P < 1024 ∧
      (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024);
  let mixedPot (O : Finset (Fin 11)) (𝒜 : Finset (Finset (Fin 11)))
      (FO B : Finset (Sym2 (Fin 11))) (PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
        2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
    16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
        2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card);
  let boardSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    let O := Finset.univ \ S
    let FO := F ∩ cliqueEdges O
    ∃ (Pcross PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) (𝒜 : Finset (Finset (Fin 11))),
      𝒜 ⊆ O.powersetCard 4 ∧
      validPairing (F \ cliqueEdges O) Pcross ∧
      validPairing FO PO ∧
      (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
      mixedPot O 𝒜 FO B PO < 1024 ∧
      (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024);
  let safe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    singleSafe S red F B ∨ boardSafe S red F B;
  let guarded (S : Finset (Fin 11)) :=
    Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin 11)) → Finset (Sym2 (Fin 11)) → Prop)
      (fun red F B => safe S red F B ∨
        (cliqueEdges S ⊆ B ∧ ∀ U : Finset (Fin 11), U.card = 5 → ¬ clique (K \ B) U))
      (fun _ prev red F B => safe S red F B ∨
        (if red then ∀ e ∈ F, prev false (F.erase e) B
         else ∃ e ∈ F, prev true (F.erase e) (insert e B)));
  ∀ (F : Finset (Sym2 (Fin 11))),
    F ⊆ K → Disjoint F (cliqueEdges S0) →
    (K \ (F ∪ cliqueEdges S0)).card = 9 →
    7 ≤ ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card →
    ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card ≤ 8 →
    guarded S0 F.card false F (cliqueEdges S0)
) := by
  dsimp only
  intro F hFK hdisj hR9 hge7 hle8
  have hcases :
      (( (⊤ : SimpleGraph (Fin 11)).edgeFinset \ (F ∪ ({7, 8, 9, 10} : Finset (Fin 11)).offDiag.image (fun p => Sym2.mk p.1 p.2))) ∩
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 11)).offDiag.image (fun p => Sym2.mk p.1 p.2)).card = 8 ∨
      (( (⊤ : SimpleGraph (Fin 11)).edgeFinset \ (F ∪ ({7, 8, 9, 10} : Finset (Fin 11)).offDiag.image (fun p => Sym2.mk p.1 p.2))) ∩
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 11)).offDiag.image (fun p => Sym2.mk p.1 p.2)).card = 7 := by
    omega
  rcases hcases with h8eq | h7eq
  · exact h8 F hFK hdisj hR9 h8eq
  · exact h7 F hFK hdisj hR9 h7eq

end

end ProofMesh.Node_p778_eleven_budget9_rO_7_8
