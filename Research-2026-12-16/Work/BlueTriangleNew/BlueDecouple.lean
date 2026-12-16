import BlueProper
import BlueAllShells
open Finset ArithmeticFunction BlueExact BlueProper BlueAllShells MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace BlueDecouple
noncomputable section

def mt (U : ℕ) : AF := (μ : AF) - cut U μ
def lt (V : ℕ) : AF := vonMangoldt - cut V vonMangoldt

theorem free (U V n : ℕ) :
    second U V n = ∑ d ∈ n.divisors, ∑ p ∈ d.divisorsAntidiagonal,
      mt U p.1 * lt V p.2 := by
  change (mt U * (lt V * ζ)) n = _
  rw [← mul_assoc, coe_mul_zeta_apply]
  simp only [ArithmeticFunction.mul_apply]

theorem cut_one : cut 1 vonMangoldt = 0 := by
  ext n
  by_cases h : n ≤ 1
  · interval_cases n <;> simp [cut]
  · simp [cut,h]

def muLog (Y : ℕ) : AF := mt Y * ArithmeticFunction.log
theorem muLog_eq (Y : ℕ) : second Y 1 = muLog Y := by
  unfold second muLog mt
  rw [cut_one, sub_zero, vonMangoldt_mul_zeta]

theorem cross (N Y Z : ℕ) :
    tri N f f + tri N (proper Y) (muLog Z) =
    tri N (first 1 Y) f + tri N f (first Z 1) -
    tri N (first 1 Y) (first Z 1) := by
  unfold tri
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ea := exact_nat 1 Y a (mem_Icc.mp ha).1
  have eb := exact_nat Z 1 b (mem_Icc.mp hb).1
  rw [tail_apply Y a (mem_Icc.mp ha).1] at ea
  rw [muLog_eq] at eb
  linear_combination (f b - first Z 1 b) * ea - proper Y a * eb
theorem cross_packet (N Y Z : ℕ) (w : ℝ → ℕ → ℂ) (h : ℝ → ℂ)
    (ok : ∀ x y : ℕ → ℝ, Integrable (fun m => h m * wave N w x m * wave N w y m)) :
    packetB N w h f f + packetB N w h (proper Y) (muLog Z) =
    packetB N w h (first 1 Y) f + packetB N w h f (first Z 1) -
    packetB N w h (first 1 Y) (first Z 1) := by
  unfold packetB
  rw [← integral_add (ok _ _) (ok _ _), ← integral_add (ok _ _) (ok _ _),
      ← integral_sub (f := fun m => h m * wave N w (first 1 Y) m * wave N w f m + h m * wave N w f m * wave N w (first Z 1) m) ((ok (first 1 Y) f).add (ok f (first Z 1))) (ok _ _)]
  apply integral_congr_ae
  filter_upwards with m
  have ea : wave N w f m = wave N w (first 1 Y) m - wave N w (proper Y) m := by
    unfold wave
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [exact_nat 1 Y a (mem_Icc.mp ha).1, tail_apply Y a (mem_Icc.mp ha).1]
    push_cast
    ring
  have eb : wave N w f m = wave N w (first Z 1) m + wave N w (muLog Z) m := by
    unfold wave
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [exact_nat Z 1 a (mem_Icc.mp ha).1, muLog_eq, Complex.ofReal_add,add_mul]
  linear_combination h m * (wave N w f m - wave N w (first Z 1) m) * ea -
    h m * wave N w (proper Y) m * eb
theorem second_vaughan (R S : ℕ) :
    (μ : AF) = cut R μ + cut S μ +
      (mt R * mt S - cut R μ * cut S μ) * ζ := by
  unfold mt
  have h : (μ : AF) * (ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  linear_combination (cut R μ + cut S μ - (μ : AF)) * h

theorem divisor_split (R S : ℕ) :
    vonMangoldt = (cut R μ + cut S μ) * ArithmeticFunction.log +
    (mt R * mt S - cut R μ * cut S μ) * ((ζ : AF) * ArithmeticFunction.log) := by
  rw [← moebius_mul_log_eq_vonMangoldt]
  conv_lhs => rw [second_vaughan R S]
  ring
def gap (U : ℕ) : AF :=
  mt U * mt U - cut U μ * cut U μ

theorem exact_second (U V : ℕ) :
    second U V = cut U μ * (lt V * ζ) +
      gap U * (lt V * ((ζ : AF) * ζ)) := by
  have h : mt U = cut U μ + gap U * ζ := by
    unfold gap mt
    have e := second_vaughan U U
    unfold mt at e
    linear_combination e
  change mt U * (lt V * ζ) = _
  rw [h]
  ring

theorem weight (U a b : ℕ) :
    mt U a * mt U b - cut U μ a * cut U μ b =
      (if U < a ∧ U < b then (1:ℝ) else if a ≤ U ∧ b ≤ U then -1 else 0) *
       ((μ a : ℝ) * (μ b : ℝ)) := by
  have eq (i : ℕ) : mt U i = (μ i : ℝ) - (if i ≤ U then (μ i : ℝ) else 0) := rfl
  rw [eq,eq]
  by_cases ha : a ≤ U <;> by_cases hb : b ≤ U <;>
    simp [cut, ha,hb, show U < a ↔ ¬ a ≤ U from not_le.symm,
      show U < b ↔ ¬ b ≤ U from not_le.symm]

theorem exact_gap (U : ℕ) :
    (vonMangoldt - (ζ : AF)) =
    (first U 1 + first U 1) + (gap U * ((ζ : AF) * ArithmeticFunction.log) + ζ) := by
  unfold first gap
  rw [cut_one,divisor_split U U]
  ring
def remainder (U : ℕ) : AF := gap U * ((ζ : AF) * ArithmeticFunction.log) + ζ

theorem sharp (N U : ℕ) :
    tri N f f = tri N (remainder U) (remainder U) +
      (2 * tri N (first U 1) f + 2 * tri N f (first U 1) -
       4 * tri N (first U 1) (first U 1)) := by
  have val (n : ℕ) (hn : 1 ≤ n) : f n = first U 1 n + first U 1 n + remainder U n := by
    have e := congrArg (fun a : AF => a n) (exact_gap U)
    have nz : n ≠ 0 := by omega
    simpa [f,nz,remainder] using e
  unfold tri
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [val a (mem_Icc.mp ha).1,val b (mem_Icc.mp hb).1]
  ring
end
end BlueDecouple
#print axioms BlueDecouple.sharp
#print axioms BlueDecouple.exact_second
#print axioms BlueDecouple.weight
#print axioms BlueDecouple.exact_gap
#print axioms BlueDecouple.second_vaughan
#print axioms BlueDecouple.divisor_split
#print axioms BlueDecouple.cross_packet
#print axioms BlueDecouple.free
#print axioms BlueDecouple.muLog_eq
#print axioms BlueDecouple.cross
