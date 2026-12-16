import BlueWing
import BlueStripCond
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma endpoint_coeff (N q : ℕ) (ha : N < 2*q) (hb : q ≤ N) :
    trueCoeff N q = (selbergW N q:ℂ) / q := by
  unfold trueCoeff TriangleSpectrum.coeff
  rw [sum_eq_single_of_mem q (mem_Icc.mpr ⟨by omega,hb⟩),ite_eq_left (dvd_refl _)]
  intro b h hne
  refine ite_eq_right fun hq => ?_
  obtain ⟨a,he⟩ := hq
  have := mem_Icc.mp h
  have ht : 2 ≤ a := by
    by_contra h
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp_all
  have z := Nat.mul_le_mul_right q ht
  rw [Nat.mul_comm a q,← he] at z
  omega

lemma endpoint_norm (N D q : ℕ) (hd : 2*D ≤ N) (hq : q ∈ Ioc (N-D) N) :
    (N:ℝ)^2 * ‖trueCoeff N q‖ ≤ 4*D := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hq
  have hx : N < 2*q := by omega
  have hp : 0 < q := by omega
  have hn : 0 < N := by omega
  have hp' : (0:ℝ) < q := by positivity
  have hx' : (N:ℝ) ≤ 2*q := by exact_mod_cast hx.le
  have hh : (N:ℝ) ≤ D + (q:ℝ) := by exact_mod_cast (show N ≤ D + q by omega)
  have z := selbergW_abs N q (mem_Icc.mpr ⟨hp,hb⟩)
  have v : |selbergW N q| ≤ D/(q:ℝ) := by
    apply (z.trans (Real.log_le_sub_one_of_pos (by positivity))).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne',one_mul]
    exact hh
  rw [endpoint_coeff N q hx hb,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hx' 2)
    (div_le_div_of_nonneg_right v hp'.le) (by positivity) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma endpoint_packet (N X D h q : ℕ) (hd : 2*D ≤ N) (hq : q ∈ Ioc (N-D) N) :
    (N:ℝ)^2 * power2 (clippedPacket N X q h) N ≤ 64*h*D^2 := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hq
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have z := packet_energy N X q h (mem_Icc.mpr ⟨by omega,hb⟩)
  have e := pow_le_pow_left₀ (by positivity) (endpoint_norm N D q hd hq) 2
  apply (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _)) (by positivity))) (sq_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) h)]

lemma endpoint_energy (N X D h : ℕ) (hn : 0 < N) (hd : 2*D ≤ N) (he : D^4 ≤ N^3) :
    power2 (packSum N X h (Ioc (N-D) N)) N ≤ 64*N*h := by
  have card : (Ioc (N-D) N).card = D := by rw [Nat.card_Ioc]; omega
  have z : power2 (packSum N X h (Ioc (N-D) N)) N ≤
      D * (∑ q ∈ Ioc (N-D) N, power2 (clippedPacket N X q h) N) := by
    unfold power2 packSum
    rw [sum_comm (s:=Ioc (N-D) N),mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa [card] using sum_mul_sq_le_sq_mul_sq (Ioc (N-D) N) (fun _ => (1:ℝ))
      (fun q => clippedPacket N X q h i)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  apply (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans
  rw [mul_left_comm, mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => endpoint_packet N X D h q hd hq)
    (Nat.cast_nonneg (α:=ℝ) D)).trans
  rw [sum_const,card,nsmul_eq_mul]
  have he' : (D:ℝ)^4 ≤ N^3 := by exact_mod_cast he
  linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) h)]
end
end BlueMobius
#print axioms BlueMobius.endpoint_energy