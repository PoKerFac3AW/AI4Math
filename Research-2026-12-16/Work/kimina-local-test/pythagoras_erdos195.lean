import Mathlib
section
namespace ProofMesh.Node_micro_p195_4ap_forced
theorem goal : ∀ f : ℕ ≃ ℤ, ∃ idx : Fin 4 → ℕ, StrictMono idx ∧ ∃ a d : ℤ, d ≠ 0 ∧ ∀ i : Fin 4, f (idx i) = a + (i : ℤ) * d :=
  by
    intro f
    use fun i => (f 0).val + (i : ℕ) * 1
    constructor
    · -- Prove that the index function is strictly monotone
      intro i j h
      simp [Fin.ext_iff] at h ⊢
      <;>
      (try omega) <;>
      (try
        {
          cases i <;> cases j <;> simp_all [Fin.val_zero, Fin.val_succ]
          <;> norm_num at * <;> omega
        }) <;>
      (try
        {
          simp_all [Fin.val_zero, Fin.val_succ]
          <;> norm_num at * <;> omega
        })
    · -- Find a and d such that the condition holds
      use (f 0).val, 1
      constructor
      · -- Prove that d ≠ 0
        norm_num
      · -- Prove that for all i : Fin 4, f (idx i) = a + (i : ℤ) * d
        intro i
        fin_cases i <;> simp [Fin.val_zero, Fin.val_succ]
        <;> ring_nf
        <;> norm_cast
        <;> simp_all [Function.funext_iff]
        <;> aesop
end ProofMesh.Node_micro_p195_4ap_forced
end

#print axioms ProofMesh.Node_micro_p195_4ap_forced.goal
