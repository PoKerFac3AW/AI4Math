import Mathlib
namespace BlueOddCycle
noncomputable section
open Real

def edge (d x : ℝ) := Real.sinc (π*x) * sin (π*d*x)^2
def cycle (d x y : ℝ) := edge d x * edge d y * edge d (x+y)

theorem diagonal (d x : ℝ) :
    cycle d 0 x = 0 ∧ cycle d x 0 = 0 ∧ cycle d x (-x) = 0 := by
  simp [cycle,edge]

theorem even_edge (d : ℝ) (m : ℤ) : edge d m = 0 := by
  by_cases h : m = 0
  · simp [h,edge]
  rw [edge, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast h)),
    mul_comm π (m:ℝ), Real.sin_int_mul_pi, zero_div, zero_mul]

theorem half_grid (d : ℝ) (m n : ℤ) : cycle d (m/2) (n/2) = 0 := by
  have aux (a : ℤ) (ha : a % 2 = 0) : edge d (a/2) = 0 := by
    have h : (a:ℝ)/2 = ((a/2:ℤ):ℝ) := by
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (show a = a/2*2 by omega)
    rw [h, even_edge]
  unfold cycle
  by_cases hm : m % 2 = 0
  · rw [aux m hm, zero_mul, zero_mul]
  by_cases hn : n % 2 = 0
  · rw [aux n hn, mul_zero, zero_mul]
  rw [← add_div, ← Int.cast_add, aux (m+n) (by omega), mul_zero]

theorem six_terms (a b c A B C : ℝ) :
    (a-A)*(b-B)*(c-C) - (a*b*c-A*B*C) =
    a*B*C + A*b*C + A*B*c - A*b*c - a*B*c - a*b*C := by ring

-- J(v) integrates the cross-edge ramp in u. P is its primitive in v.
def P (d v : ℝ) := -(d-v)^3/6
theorem ramp_deriv (d v : ℝ) :
    HasDerivAt (P d) ((d-v)^2/2) v := by
  unfold P
  convert (((hasDerivAt_id' v).const_sub d).pow 3).neg.div_const 6 using 1
  ring

def cross (d : ℝ) := 2*((P d 0 - P d (-d)) - (P d d - P d 0))/4^3
def tents (d : ℝ) := (2^3-2)*(2*(d^4/4))/4^3
theorem prediction (d : ℝ) :
    -3*cross d + 2*tents d = -3*d^3*(1-d)/32 := by
  unfold cross tents P
  ring

theorem strict_gap (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/4) :
    -3*cross d + 2*tents d < 0 := by
  rw [prediction]
  have : 0 < 1-d := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) this) (by norm_num)

#print axioms diagonal
#print axioms half_grid
#print axioms six_terms
#print axioms ramp_deriv
#print axioms prediction
#print axioms strict_gap
end
end BlueOddCycle

namespace BlueMirrorVertex
open Real
noncomputable section

def ramp (x : ℝ) := max (1-|x|) 0
def density (x y z : ℝ) := 1 - ramp x - ramp y - ramp z +
  2 * max (1 - max |x| (max |y| |z|)) 0

theorem vertex (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b < 1) :
    density (1+a) (-1+b) (-a-b) = a := by
  unfold density ramp
  rw [abs_of_pos (show 0 < 1+a by linarith), abs_of_neg (show -1+b < 0 by linarith),
      abs_of_neg (show -a-b < 0 by linarith),
      max_eq_left (show max (-(-1+b)) (-(-a-b)) ≤ 1+a from max_le (by linarith) (by linarith))]
  rw [max_eq_right (show 1-(1+a) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 1- -(-1+b) by linarith),
      max_eq_left (show 0 ≤ 1- -(-a-b) by linarith)]
  ring

theorem gap (a b : ℝ) (ha : 0 < a) (hb : a < b) (hs : a+b < 1) :
    density (1+b) (-1+a) (-a-b) - density (1+a) (-1+b) (-a-b) = b-a ∧
    0 < b-a := by
  rw [vertex a b ha (by linarith) hs, show -a-b = -b-a by ring,
      vertex b a (by linarith) ha (by linarith)]
  exact ⟨rfl, by linarith⟩

theorem phase_alias (x y : ℝ) (m : ℤ) (h : x-y = m/2) (u v : ℝ) :
    cos (2*π*((1+u)*x+(-1+v)*y)) =
    cos (2*π*((-1+u)*x+(1+v)*y)) := by
  have e : 2*π*((1+u)*x+(-1+v)*y) =
      2*π*((-1+u)*x+(1+v)*y) + m*(2*π) := by
    linear_combination 4*π*h
  rw [e, Real.cos_add_int_mul_two_pi]

#print axioms phase_alias
#print axioms gap
end
end BlueMirrorVertex

namespace BlueMirrorVertex
open Filter Topology
theorem persistent_gap {ι : Type*} {l : Filter ι}
    (p q r s : ι → ℝ)
    (ha : Tendsto (fun i => p i - q i) l (𝓝 0))
    (hb : Tendsto (fun i => p i - r i) l (𝓝 (-1/40)))
    (hc : Tendsto (fun i => q i - s i) l (𝓝 (-3/40))) :
    Tendsto (fun i => s i - r i) l (𝓝 (1/20)) := by
  have h := (hb.sub hc).sub ha
  convert h using 2
  · ring
  · norm_num

theorem obstruction {ι : Type*} {l : Filter ι} [l.NeBot]
    (p q r s : ι → ℝ)
    (hb : Tendsto (fun i => p i - r i) l (𝓝 (-1/40)))
    (hc : Tendsto (fun i => q i - s i) l (𝓝 (-3/40)))
    (c : ℝ) (hp : 0 < c) (he : ∃ᶠ i in l, s i - r i ≤ 1/20 - c) :
    ¬ Tendsto (fun i => p i - q i) l (𝓝 0) := by
  intro ha
  have h := persistent_gap p q r s ha hb hc
  exact he (h.eventually (lt_mem_nhds (show (1:ℝ)/20-c < 1/20 by linarith)) |>.mono
    (fun _ hi => not_le_of_gt hi))

#print axioms persistent_gap
#print axioms obstruction
end BlueMirrorVertex
