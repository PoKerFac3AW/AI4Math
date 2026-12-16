import TriangleHaar
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma cubic_one (N : ℕ) (hn : 3 ≤ N) :
    cubic N 1 = tri N raw raw + (5*line raw N - 2*line raw (N-1))/6 := by
  obtain ⟨n,rfl⟩ : ∃ n, N=n+3 := ⟨N-3,by omega⟩
  unfold cubic
  norm_num [show n+3-1=n+2 by omega, show n+3-2=n+1 by omega,
    show n+3-3=n by omega]
  rw [accum_step (n+2),accum_step (n+1),accum_step n,step (n+2),step (n+1)]
  ring

lemma cubic_end (N h : ℕ) (hh : 0 < h) (B : ℝ)
    (cr : ∀ m ≤ N, (∑ i ∈ range (m+1), (Chebyshev.psi i - (i:ℝ))^2) ≤ B) :
    |cubic N h| ≤ 7*B/h := by
  have a (m : ℕ) (hm : m ≤ N) : |accum m| ≤ B := by
    have z := tail_eq raw (le_refl m)
    rw [smooth_eq,Nat.sub_self,accum_zero,sub_zero] at z
    rw [← z]
    apply (energy_le _ _ _).trans
    rw [coarse_psi]
    exact cr m hm
  unfold cubic
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<6*h)]
  field_simp
  have b := abs_le.mp (a N le_rfl)
  have c := abs_le.mp (a (N-h) (by omega))
  have d := abs_le.mp (a (N-2*h) (by omega))
  have e := abs_le.mp (a (N-3*h) (by omega))
  rw [abs_le]; constructor <;> linarith

lemma cubic_target (N L : ℕ) (hn : 3 ≤ N) (B : ℝ)
    (cr : ∀ m ≤ N, (∑ i ∈ range (m+1), (Chebyshev.psi i - (i:ℝ))^2) ≤ B) :
    |tri N raw raw - ∑ k ∈ range L, hband raw N (2^k)| ≤
      12*N*Real.log N + 7*B/(2:ℝ)^L := by
  have e := cubic_series N L
  rw [cubic_one N hn] at e
  have a := abs_le.mp (diag_line N N (by omega) le_rfl)
  have b := abs_le.mp (diag_line (N-1) N (by omega) (by omega))
  have c := cubic_end N (2^L) (by positivity) B cr
  push_cast at c
  obtain ⟨d,f⟩ := abs_le.mp c
  rw [abs_le]; constructor <;> linarith

end
end TriangleSharp
#print axioms TriangleSharp.cubic_target
