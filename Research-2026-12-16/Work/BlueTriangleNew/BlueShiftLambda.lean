import BlueShiftPrime
open Finset CentralSelberg Filter ArithmeticFunction
namespace BlueShiftSieve
noncomputable section
set_option maxHeartbeats 1300000

lemma tail (N h : ℕ) (hN : 3 ≤ N) (hh : h ≤ N) :
    (∑ n ∈ Ico N (N+N) with ¬(n+h).Prime, vonMangoldt (n+h))
      ≤ 2*Real.sqrt ((3*N:ℕ):ℝ)*Real.log ((3*N:ℕ):ℝ) := by
  let s := (Ico N (N+N)).filter fun n => ¬(n+h).Prime
  have hsub : s.image (fun n => n+h) ⊆
      (Ioc 0 ⌊((3*N:ℕ):ℝ)⌋₊).filter (fun n => ¬n.Prime) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4⟩ := mem_Ico.mp h1
    rw [Nat.floor_natCast]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h2⟩
  have hi : Set.InjOn (fun n : ℕ => n+h) s := fun a _ b _ he => Nat.add_right_cancel he
  have hu := Chebyshev.psi_sub_theta_le (x := ((3*N:ℕ):ℝ))
    (by exact_mod_cast (by omega : 1 ≤ (3*N:ℕ)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hu
  rw [← sum_image (f := vonMangoldt) hi]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans hu

theorem shifted_lambda :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ N →
    (∑ n ∈ Ico N (N+N), vonMangoldt n * vonMangoldt (n+h)) ≤ 16468*(N:ℝ)*singular h := by
  have hli := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  have hlim : Tendsto (fun N : ℕ => ((3*N:ℕ):ℝ)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    exact tendsto_atTop_mono (fun n => by change n ≤ 3*n; omega) tendsto_id
  filter_upwards [hlim.eventually hli,prime_bound,eventually_ge_atTop 3] with N hbig hbound hN
  intro h h0 hh
  let M := ((3*N:ℕ):ℝ)
  let L := Real.log M
  have hM : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ (3*N:ℕ))
  have hLN : 0 ≤ L := Real.log_nonneg hM
  have hM0 : 0 ≤ M := by linarith
  have hbig' : L^2 ≤ Real.sqrt M := by
    have hr : M^(1/2:ℝ) = Real.sqrt M := (Real.sqrt_eq_rpow _).symm
    change ‖Real.log M ^ (2:ℝ)‖ ≤ (1:ℝ)*‖M^(1/2:ℝ)‖ at hbig
    simpa only [Real.norm_eq_abs,Real.rpow_ofNat,abs_of_nonneg (sq_nonneg (Real.log M)),one_mul,
      hr,abs_of_nonneg (Real.sqrt_nonneg _)] using hbig
  have hcomp : L^2 ≤ 4*(Real.log N)^2 := by
    have hn : 0 < (N:ℝ) := by positivity
    have he : L = Real.log 3 + Real.log N := by unfold L M;push_cast;rw [Real.log_mul (by norm_num) hn.ne']
    have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hN : (3:ℝ) ≤ N)
    nlinarith [pow_le_pow_left₀ hLN (show L ≤ 2 * Real.log N by linarith) 2]
  have H (n : ℕ) (hn : n ∈ Ico N (N+N)) :
      vonMangoldt n * vonMangoldt (n+h) ≤
        (if n.Prime ∧ (n+h).Prime then L^2 else 0) +
        (if ¬n.Prime then L * vonMangoldt n else 0) +
        (if ¬(n+h).Prime then L * vonMangoldt (n+h) else 0) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hn0 : 0 < n := by omega
    have hp : vonMangoldt n ≤ L := vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by unfold M; exact_mod_cast (by omega : n ≤ 3*N)))
    have hq : vonMangoldt (n+h) ≤ L := vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by unfold M; exact_mod_cast (by omega : n+h ≤ 3*N)))
    have h1 := mul_le_mul hp hq vonMangoldt_nonneg hLN
    have h2 := mul_le_mul_of_nonneg_right hp (vonMangoldt_nonneg (n := n+h))
    have h3 := mul_le_mul_of_nonneg_left hq (vonMangoldt_nonneg (n := n))
    split_ifs <;> first | grind | nlinarith
  refine (sum_le_sum H).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,nsmul_eq_mul,← mul_sum,← mul_sum]
  have ht0 := tail N 0 hN (Nat.zero_le _)
  simp only [Nat.add_zero] at ht0
  have ht := tail N h hN hh
  have hu : L*(2*Real.sqrt M*L) ≤ 6*(N:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hbig' (Real.sqrt_nonneg M)
    rw [← sq,Real.sq_sqrt hM0] at h1
    have he : M=3*(N:ℝ) := by unfold M;push_cast;rfl
    linarith
  have p1 := (mul_le_mul_of_nonneg_left ht0 hLN).trans hu
  have p2 := (mul_le_mul_of_nonneg_left ht hLN).trans hu
  have p3 := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg (α := ℝ) (primes N h).card)
  have p4 := hbound h h0
  have p5 := mul_le_mul_of_nonneg_left (singular_one_le h) (Nat.cast_nonneg (α := ℝ) N)
  unfold primes at p3 p4
  linarith

#print axioms shifted_lambda
end
end BlueShiftSieve

