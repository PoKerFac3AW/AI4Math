import BlueFullSelberg
import BlueRoughTail
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical

namespace TriangleSpectrum
noncomputable section

def trueCoeff (N : ℕ) := coeff N (selbergW N)

def numerator (N q h a : ℕ) : ℂ :=
  if a.Coprime q then trueCoeff N q * response ((a:ℝ)/q) h else 0

def packet (N q h i : ℕ) : ℂ :=
  ∑ a ∈ range q, numerator N q h a * e ((i:ℝ)*a/q)

def clippedPacket (N X q h i : ℕ) : ℝ :=
  if X < i then (packet N q h i).re else 0

def rawClipped (X h i : ℕ) : ℝ :=
  if X < i then haar raw h i else 0

theorem sum_packet (N h i : ℕ) :
    signal N h (trueCoeff N) i = ∑ q ∈ Icc 1 N, packet N q h i := by
  unfold signal fareyPairs
  rw [sum_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [sum_image (fun a _ b _ he => (Prod.mk.inj he).2),sum_filter]
    unfold packet
    refine sum_congr rfl fun a _ => ?_
    simp only [numerator,amp,fareyFraction,ite_mul,zero_mul]
    rw [div_mul_eq_mul_div, mul_comm (a:ℝ)]
  · intro q _ r _ hqr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact hqr (Prod.mk.inj he).1.symm

theorem raw_exact_packets (N X h i : ℕ) (hn : 0 < N) (hx : 2*h+1 ≤ X) (hi : i ≤ N) :
    rawClipped X h i = ∑ q ∈ Icc 1 N, clippedPacket N X q h i := by
  by_cases a : X < i
  · simp only [rawClipped,clippedPacket,ite_eq_left a,← Complex.re_sum,← sum_packet]
    have z (m : ℕ) (hm : 1 < m) (hN : m ≤ N) : tailR N m = 0 := by
      rw [exact_long_tail N m hn hm]
      refine sum_eq_zero fun d hd => ?_
      obtain ⟨hh,j⟩ := mem_filter.mp hd
      exact False.elim ((not_le.mpr j) ((Nat.le_of_dvd (by omega : 0 < m)
        (Nat.dvd_of_mem_divisors hh)).trans hN))
    apply sub_eq_zero.mp
    rw [trueCoeff,haar_of_tail _ _ _ (by omega),haar,box_offsets _ _ _ (by omega),
      box_offsets _ _ _ (by omega)]
    rw [sum_eq_zero (s:= range h) (f:=fun d => tailR N (i-d))
      (fun d hd => z _ (by have := mem_range.mp hd; omega) (by omega)),
      sum_eq_zero (s:= range h) (f:=fun d => tailR N (i-h-d))
      (fun d hd => z _ (by have := mem_range.mp hd; omega) (by omega)),sub_zero]
  · simp [rawClipped,clippedPacket,a]

theorem packet_period (N q h i : ℕ) (hq : 0 < q) :
    packet N q h (q+i) = packet N q h i := by
  unfold packet
  refine sum_congr rfl fun a _ => ?_
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have v : (↑(q+i:ℕ):ℝ)*a/q = (i:ℝ)*a/q + (↑(a:ℤ):ℝ) := by
    push_cast; field_simp; ring
  rw [v,e_add_int]

lemma packet_period_power (N q h k : ℕ) (hq : 0 < q) :
    (∑ i ∈ range (q*k), ‖packet N q h i‖^2) =
      (k:ℝ) * ∑ i ∈ range q, ‖packet N q h i‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (q*k), sum_range_add]
    simp_rw [packet_period N q h _ hq]
    rw [ih,Nat.cast_succ]; ring

theorem packet_period_sum (N q h : ℕ) (hq : 0 < q) :
    (∑ i ∈ range q, ‖packet N q h i‖^2) ≤
      (q:ℝ) * (‖trueCoeff N q‖^2 * (2*(q:ℝ)*h)) := by
  unfold packet
  rw [← parseval_mod_prime q hq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ a ∈ range q, ‖trueCoeff N q‖^2 * ‖response ((a:ℝ)/q) h‖^2 := by
      refine sum_le_sum fun a _ => ?_
      unfold numerator
      split
      · rw [norm_mul,mul_pow]
      · rw [norm_zero]; norm_num; positivity
    _ ≤ _ := by
      rw [← mul_sum,exact_response_power q h hq]
      have hm : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
        exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
      gcongr

theorem packet_energy (N X q h : ℕ) (hq : q ∈ Icc 1 N) :
    power2 (clippedPacket N X q h) N ≤ 4*(N:ℝ)*h*(q*‖trueCoeff N q‖^2) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hq
  have e : N+1 ≤ q*(N/q+1) := Nat.lt_mul_div_succ N a
  calc
    _ ≤ ∑ i ∈ range (N+1), ‖packet N q h i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      unfold clippedPacket
      split
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      · norm_num
    _ ≤ ∑ i ∈ range (q*(N/q+1)), ‖packet N q h i‖^2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [packet_period_power N q h _ a]
      apply (mul_le_mul_of_nonneg_left (packet_period_sum N q h a) (by positivity :
        (0:ℝ) ≤ (↑(N/q+1:ℕ):ℝ))).trans
      have u : (↑(N/q+1:ℕ):ℝ)*q ≤ 2*N := by
        exact_mod_cast (show (N/q+1)*q ≤ 2*N by rw [add_mul,one_mul]; have := Nat.div_mul_le_self N q;omega)
      linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ (q:ℝ)*h*‖trueCoeff N q‖^2 by positivity)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.raw_exact_packets
#print axioms TriangleSpectrum.packet_energy

