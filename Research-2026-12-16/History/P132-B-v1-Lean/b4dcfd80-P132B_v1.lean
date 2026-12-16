import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue




/- P132 interior v1. Offline assembler DRAFT, not Lean checked.
   The two geometric bounds are explicit arguments, not axioms and not proved
   here. They are precisely the paper-to-Lean work that remains. -/

open scoped Classical
namespace BlueP132V1Assembly
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Pairs := Plane × Plane

noncomputable def radii (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

noncomputable def allBlue (A : Finset Plane) (s : ℝ) : Finset Pairs :=
  A.offDiag.filter (fun p => dist p.1 p.2 = s)

-- Use an arbitrary label only on the finite subtype; no order on the plane needed.
noncomputable def rank (A : Finset Plane) (x : Plane) : ℕ :=
  if h : x ∈ A then ((Fintype.equivFin (↥A)) ⟨x, h⟩).val else 0

private theorem rank_inj_on (A : Finset Plane) {x y : Plane}
    (hx : x ∈ A) (hy : y ∈ A) (h : rank A x = rank A y) : x = y := by
  have he :
      (Fintype.equivFin (↥A)) (⟨x,hx⟩ : ↥A) =
      (Fintype.equivFin (↥A)) (⟨y,hy⟩ : ↥A) := by
    apply Fin.ext
    simpa only [rank, dif_pos hx, dif_pos hy] using h
  exact congrArg Subtype.val ((Fintype.equivFin (↥A)).injective he)

noncomputable def blueUp (A : Finset Plane) (s : ℝ) : Finset Pairs :=
  (allBlue A s).filter (fun p => rank A p.1 < rank A p.2)

noncomputable def blueDown (A : Finset Plane) (s : ℝ) : Finset Pairs :=
  (allBlue A s).filter (fun p => rank A p.2 < rank A p.1)

theorem mem_allBlue {A : Finset Plane} {s : ℝ} {p : Pairs} :
    p ∈ allBlue A s ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 = s := by
  simp [allBlue, Finset.mem_offDiag, and_assoc]

private theorem blue_swap {A : Finset Plane} {s : ℝ} {p : Pairs}
    (hp : p ∈ allBlue A s) : p.swap ∈ allBlue A s := by
  rcases mem_allBlue.mp hp with ⟨hx, hy, hn, hd⟩
  exact mem_allBlue.mpr ⟨hy,hx,Ne.symm hn, (dist_comm p.2 p.1).trans hd⟩

private theorem blue_partition (A : Finset Plane) (s : ℝ) :
    blueUp A s ∪ blueDown A s = allBlue A s := by
  ext p
  change (p ∈ blueUp A s ∪ blueDown A s) ↔ p ∈ allBlue A s
  rw [Finset.mem_union]
  simp only [blueUp, blueDown, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases mem_allBlue.mp h with ⟨hx,hy,hne,_⟩
    have hr : rank A p.1 ≠ rank A p.2 := fun e => hne (rank_inj_on A hx hy e)
    rcases lt_or_gt_of_ne hr with hh | hh
    · exact Or.inl ⟨h, hh⟩
    · exact Or.inr ⟨h, hh⟩

private theorem blue_disjoint (A : Finset Plane) (s : ℝ) :
    Disjoint (blueUp A s) (blueDown A s) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hu hd
  exact (not_lt_of_ge ((Finset.mem_filter.mp hd).2.le))
    ((Finset.mem_filter.mp hu).2)

private theorem oriented_card_eq (A : Finset Plane) (s : ℝ) :
    (blueUp A s).card = (blueDown A s).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨blue_swap he, ho⟩
  · intro p hp q hq hs
    exact Prod.ext (congrArg Prod.snd hs) (congrArg Prod.fst hs)
  · intro q hq
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hq
    refine ⟨q.swap, Finset.mem_filter.mpr ⟨blue_swap he, ho⟩, ?_⟩
    exact Prod.ext rfl rfl

theorem ordered_count_two_mul (A : Finset Plane) (s : ℝ) :
    (allBlue A s).card = 2 * (blueUp A s).card := by
  rw [← blue_partition A s, Finset.card_union_of_disjoint (blue_disjoint A s),
    ← oriented_card_eq A s, two_mul]

/-- Geometric inputs precisely as read from v1, keeping the unused premises
    rather than weakening the formal interface prematurely. -/
structure Geometry (A : Finset Plane) (D s t : ℝ) (z a b : Plane) : Prop where
  many : 5 ≤ A.card
  diam_mem : D ∈ radii A
  diam_max : ∀ d ∈ radii A, d ≤ D
  blue_mem : s ∈ radii A
  blue_lt : s < D
  blue_max : ∀ d ∈ radii A, d < D → d ≤ s
  third_mem : t ∈ radii A
  third_lt : t < s
  third_max : ∀ d ∈ radii A, d < s → d ≤ t
  gap : D + t < 2 * s
  wide : D^2 ≤ 2*t^2
  z_mem : z ∈ A
  a_mem : a ∈ A
  b_mem : b ∈ A
  za : dist z a = t
  zb : dist z b = t
  ab : dist a b = D
  no_escape : ∀ p ∈ A, dist p z ≤ t

def fnext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasOddRedCycle (A : Finset Plane) (D : ℝ) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧
  ∃ v : Fin n → Plane, Function.Injective v ∧ (∀ i, v i ∈ A) ∧
    ∀ i, dist (v i) (v (fnext i)) = D

-- These abbreviations are interfaces, not supplied results.
abbrev OddRingBound : Prop :=
  ∀ (A : Finset Plane) (D s t : ℝ) (z a b : Plane),
    Geometry A D s t z a b → HasOddRedCycle A D → (blueUp A s).card ≤ A.card

abbrev NoOddRingBound : Prop :=
  ∀ (A : Finset Plane) (D s t : ℝ) (z a b : Plane),
    Geometry A D s t z a b → ¬ HasOddRedCycle A D → (blueUp A s).card ≤ A.card

theorem dispose_frozen_from_geometry_counts
    (ring : OddRingBound) (forest : NoOddRingBound) :
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card →
      let R := A.offDiag.image (fun p => dist p.1 p.2)
      ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
      (∀ d ∈ R, d < D → 2*A.card < (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) →
      ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
      ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
      D+t < 2*s → D^2 ≤ 2*t^2 →
      ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
      (∀ p ∈ A, dist p z ≤ t) →
      let I := A.filter (fun p => dist p z < t)
      let B := A.filter (fun p => dist p z = t)
      ((I.product I).filter (fun p => dist p.1 p.2 = s)).card + 4 ≤ 2*B.card) := by
  intro A hN R D hD hDmax hfreq s hs hsD hsmax t ht hts htmax hgap hwide
    z hz a ha b hb hza hzb hab hno I B
  have hG : Geometry A D s t z a b :=
    ⟨hN,hD,hDmax,hs,hsD,hsmax,ht,hts,htmax,hgap,hwide,hz,ha,hb,hza,hzb,hab,hno⟩
  have hU : (blueUp A s).card ≤ A.card := by
    by_cases h : HasOddRedCycle A D
    · exact ring A D s t z a b hG h
    · exact forest A D s t z a b hG h
  have hF : 2*A.card < (allBlue A s).card := hfreq s hs hsD
  rw [ordered_count_two_mul] at hF
  omega

/-- Pure arithmetic handoff; no finite graph relation is inferred here. -/
theorem additive_budget {total y t internal excess : ℕ}
    (hy : 1 ≤ y) (hdecomp : total ≤ (y-1) + internal + excess)
    (hpay : internal + excess ≤ t + 1) : total ≤ y+t := by
  omega

theorem odd_ring_budget {total hsize tsize internal doubleCount : ℕ}
    (hh : 1 ≤ hsize) (hdecomp : total ≤ hsize-1 + internal + doubleCount)
    (ht : internal + doubleCount ≤ tsize) : total < hsize+tsize := by
  omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.dispose_frozen_from_geometry_counts

/- P132 B coordinate normalization. Offline draft, uncompiled.
   Narrow imports copied from existing checked coordinate modules. -/

namespace BlueP132BFrame
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def Sq (x y X Y : ℝ) : ℝ := (x-X)^2+(y-Y)^2

theorem original_sq (p q : Plane) :
    Sq (p 0) (p 1) (q 0) (q 1) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Sq, Real.dist_eq]

structure AnchorFrame (z a b : Plane) (D t : ℝ) where
  X : Plane → ℝ
  Y : Plane → ℝ
  h : ℝ
  metric : ∀ p q, Sq (X p) (Y p) (X q) (Y q) = dist p q ^ 2
  Xa : X a = 0
  Ya : Y a = 0
  Xb : X b = D
  Yb : Y b = 0
  Xz : X z = D/2
  Yz : Y z = h
  height_sq : h^2 = t^2-D^2/4
  height_ge : D/2 ≤ h

/-- Algebraic Euclidean frame: translate at a, take dot and determinant
    against b-a, then reflect vertically if necessary. Only division by D. -/
noncomputable def make (z a b : Plane) (D t : ℝ)
    (hD : 0 < D) (hza : dist z a = t) (hzb : dist z b = t)
    (hab : dist a b = D) (hwide : D^2 ≤ 2*t^2) : AnchorFrame z a b D t := by
  let dx : ℝ := b 0-a 0
  let dy : ℝ := b 1-a 1
  let u : Plane → ℝ := fun p => p 0-a 0
  let v : Plane → ℝ := fun p => p 1-a 1
  let nX : Plane → ℝ := fun p => dx*u p+dy*v p
  let nY : Plane → ℝ := fun p => dx*v p-dy*u p
  let X : Plane → ℝ := fun p => nX p/D
  let Y₀ : Plane → ℝ := fun p => nY p/D
  let e : ℝ := if 0 ≤ Y₀ z then 1 else -1
  let Y : Plane → ℝ := fun p => e*Y₀ p
  have h0 : D ≠ 0 := ne_of_gt hD
  have hn : dx^2+dy^2 = D^2 := by
    calc
      dx^2+dy^2 = dist b a ^ 2 := original_sq b a
      _ = D^2 := by rw [dist_comm b a, hab]
  have he : e^2 = 1 := by
    by_cases hh : 0 ≤ Y₀ z <;> norm_num [e, hh]
  have hzY : 0 ≤ Y z := by
    by_cases hh : 0 ≤ Y₀ z
    · simpa only [Y, e, if_pos hh, one_mul] using hh
    · have hneg : 0 ≤ -(Y₀ z) := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hh))
      simpa only [Y, e, if_neg hh, neg_mul, one_mul] using hneg
  have metric : ∀ p q, Sq (X p) (Y p) (X q) (Y q) = dist p q ^ 2 := by
    intro p q
    let up : ℝ := p 0-q 0
    let vp : ℝ := p 1-q 1
    have hX : X p-X q = (dx*up+dy*vp)/D := by
      dsimp [X, nX, u, v, up, vp]
      ring
    have hY : Y p-Y q = e*((dx*vp-dy*up)/D) := by
      dsimp [Y, Y₀, nY, u, v, up, vp]
      ring
    have halg : (dx*up+dy*vp)^2+(dx*vp-dy*up)^2 = (dx^2+dy^2)*(up^2+vp^2) := by
      ring
    calc
      Sq (X p) (Y p) (X q) (Y q) =
          ((dx*up+dy*vp)/D)^2+(e*((dx*vp-dy*up)/D))^2 := by
        unfold Sq
        rw [hX,hY]
      _ = (((dx*up+dy*vp)^2)+((dx*vp-dy*up)^2))/D^2 := by
        rw [mul_pow, he, one_mul]
        ring
      _ = (D^2*(up^2+vp^2))/D^2 := by rw [halg, hn]
      _ = up^2+vp^2 := by field_simp [h0] <;> ring
      _ = dist p q ^ 2 := original_sq p q
  have hXa : X a = 0 := by simp [X, nX, u, v]
  have hYa : Y a = 0 := by simp [Y, Y₀, nY, u, v]
  have hbX : nX b = D^2 := by
    change dx*dx+dy*dy = _
    nlinarith only [hn]
  have hXb : X b = D := by
    change nX b/D = D
    rw [hbX]
    field_simp [h0] <;> ring
  have hbY : nY b = 0 := by
    change dx*dy-dy*dx = _
    ring
  have hYb : Y b = 0 := by
    change e*(nY b/D) = 0
    rw [hbY, zero_div, mul_zero]
  have da := metric z a
  have db := metric z b
  simp only [Sq,hXa,hYa,sub_zero,hza] at da
  simp only [Sq,hXb,hYb,sub_zero,hzb] at db
  have hxprod : D*(2*X z-D)=0 := by nlinarith only [da, db]
  have hXz : X z = D/2 := by
    rcases mul_eq_zero.mp hxprod with bad | good
    · exact (h0 bad).elim
    · linarith only [good]
  have hheight : (Y z)^2 = t^2-D^2/4 := by
    rw [hXz] at da
    nlinarith only [da]
  have hge : D/2 ≤ Y z := by
    by_contra! hh
    have hprod : 0 < (D/2-Y z)*(D/2+Y z) :=
      mul_pos (sub_pos.mpr hh) (by linarith only [hD,hzY])
    nlinarith only [hprod, hheight, hwide]
  exact ⟨X,Y,Y z,metric,hXa,hYa,hXb,hYb,hXz,rfl,hheight,hge⟩

variable {z a b : Plane} {D t : ℝ}

/-- Coordinates used by the checked three-disc kernel (z at the origin). -/
def lensX (F : AnchorFrame z a b D t) (p : Plane) : ℝ := F.h-F.Y p
noncomputable def lensY (F : AnchorFrame z a b D t) (p : Plane) : ℝ := D/2-F.X p

theorem lens_metric (F : AnchorFrame z a b D t) (p q : Plane) :
    Sq (lensX F p) (lensY F p) (lensX F q) (lensY F q) = dist p q ^ 2 := by
  rw [← F.metric p q]
  unfold Sq lensX lensY
  ring

theorem lens_center_z (F : AnchorFrame z a b D t) :
    lensX F z = 0 ∧ lensY F z = 0 := by
  simp [lensX, lensY, F.Xz, F.Yz]

theorem lens_center_a (F : AnchorFrame z a b D t) :
    lensX F a = F.h ∧ lensY F a = D/2 := by
  simp [lensX, lensY, F.Xa, F.Ya]

theorem lens_center_b (F : AnchorFrame z a b D t) :
    lensX F b = F.h ∧ lensY F b = -(D/2) := by
  simp only [lensX,lensY,F.Xb,F.Yb,sub_zero,true_and]
  ring

/-- Isolate squares-to-metric from all coordinate geometry. -/
theorem dist_le_of_sq_le {p q : Plane} {t : ℝ} (ht : 0 ≤ t)
    (h : dist p q ^ 2 ≤ t^2) : dist p q ≤ t := by
  by_contra! hh
  have hh' : 0 < (dist p q-t)*(dist p q+t) :=
    mul_pos (sub_pos.mpr hh) (by linarith only [hh, ht])
  nlinarith only [h, hh']

theorem sq_le_of_dist_le {p q : Plane} {t : ℝ} (h : dist p q ≤ t) :
    dist p q ^ 2 ≤ t^2 := by
  have hn : 0 ≤ dist p q := dist_nonneg
  have hh : 0 ≤ (t-dist p q)*(t+dist p q) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith only [h,hn])
  nlinarith only [hh]

end BlueP132BFrame


namespace BlueP132ArcKernel

def sqNorm (x y : ℝ) := x^2+y^2
def dot (a b x y : ℝ) := a*x+b*y
def sqDist (a b x y : ℝ) := (a-x)^2+(b-y)^2

/-- Horizontal-coordinate chord interpolation proves the same-side circular
arc min-dot rule without explicit angles or trig. -/
theorem same_half_circle_dot_ge_mix
    (R ux uy vx vy wx wy px py A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A+B=1)
    (hU : sqNorm ux uy=R^2) (hV : sqNorm vx vy=R^2)
    (hW : sqNorm wx wy=R^2) (hX : wx=A*ux+B*vx)
    (hUY : 0 ≤ uy) (hVY : 0 ≤ vy) (hWY : 0 ≤ wy) (hPY : 0 ≤ py) :
    A*dot px py ux uy+B*dot px py vx vy ≤ dot px py wx wy := by
  let ly := A*uy+B*vy
  have hly : 0 ≤ ly := by dsimp [ly]; positivity
  have hmix : sqNorm wx ly =
      A*sqNorm ux uy+B*sqNorm vx vy-A*B*sqDist ux uy vx vy := by
    rw [hX]
    dsimp [ly,sqNorm,sqDist]
    rw [show B=1-A by linarith]
    ring
  rw [hU,hV] at hmix
  have hRm : A*R^2+B*R^2 = R^2 := by linear_combination R^2*hAB
  have hpen : 0 ≤ A*B*sqDist ux uy vx vy := by
    dsimp [sqDist]
    positivity
  have hySq : ly^2 ≤ wy^2 := by
    rw [hRm] at hmix
    unfold sqNorm at hmix hW
    linarith
  have hy : ly ≤ wy := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < ly+wy by linarith)]
  have he := mul_le_mul_of_nonneg_left hy hPY
  dsimp [ly] at he
  dsimp [dot]
  rw [hX]
  nlinarith

/-- Consequently the farthest distance on such a genuine circular arc is
bounded by a max of endpoint distances. -/
theorem same_half_circle_dist_endpoint_bound
    (R M ux uy vx vy wx wy px py A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A+B=1)
    (hU : sqNorm ux uy=R^2) (hV : sqNorm vx vy=R^2)
    (hW : sqNorm wx wy=R^2) (hX : wx=A*ux+B*vx)
    (hUY : 0 ≤ uy) (hVY : 0 ≤ vy) (hWY : 0 ≤ wy) (hPY : 0 ≤ py)
    (hpU : sqDist px py ux uy ≤ M) (hpV : sqDist px py vx vy ≤ M) :
    sqDist px py wx wy ≤ M := by
  have hh := same_half_circle_dot_ge_mix R ux uy vx vy wx wy px py A B
    hA hB hAB hU hV hW hX hUY hVY hWY hPY
  have hVal (x y : ℝ) (hn : sqNorm x y=R^2) :
      sqDist px py x y = sqNorm px py+R^2-2*dot px py x y := by
    unfold sqDist sqNorm dot at *
    linear_combination hn
  have hsum : A*M+B*M=M := by linear_combination M*hAB
  have hp := add_le_add (mul_le_mul_of_nonneg_left hpU hA) (mul_le_mul_of_nonneg_left hpV hB)
  rw [hsum, hVal ux uy hU, hVal vx vy hV] at hp
  have hsum' : A*(sqNorm px py+R^2)+B*(sqNorm px py+R^2) = sqNorm px py+R^2 := by
    linear_combination (sqNorm px py+R^2)*hAB
  rw [hVal wx wy hW]
  nlinarith

/-- The two nonzero endpoints of the 3-disc t-lens are the rotations of
the upper/lower anchors by 60 degrees, and are at mutual distance < t.
Only their algebraic coordinates are used here. -/
theorem three_lens_corner_coordinates (t h L k : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hh : L ≤ h)
    (hwide : t < 2*L) (hn : h^2+L^2=t^2)
    (hk : 1 < k) (hk2 : k^2=3) :
    let x := (h+k*L)/2
    let y := (k*h-L)/2
    0 < x ∧ 0 < y ∧ x^2+y^2=t^2 ∧
    (x-h)^2+(-y-L)^2=t^2 ∧ (2*y)^2<t^2 := by
  dsimp
  have hh0 : 0 < h := lt_of_lt_of_le hL hh
  have hkh : h < k*h := by nlinarith [mul_pos (sub_pos.mpr hk) hh0]
  have hxl : 0 < (h+k*L)/2 := by
    have hp : 0 < k*L := mul_pos (by linarith) hL
    linarith
  have hyl : 0 < (k*h-L)/2 := by linarith
  have hnorm : ((h+k*L)/2)^2+((k*h-L)/2)^2=t^2 := by
    linear_combination hn + (h^2+L^2)/4*hk2
  have hnorm' : ((h+k*L)/2-h)^2+(-((k*h-L)/2)-L)^2=t^2 := by
    linear_combination hn + (h^2+L^2)/4*hk2
  have hs : (k*h)^2 < (t+L)^2 := by
    have hm := mul_pos (sub_pos.mpr hwide) (show 0 < 2*(t+L) by linarith)
    have he : (t+L)^2-(k*h)^2 = (2*L-t)*(2*(t+L)) := by
      linear_combination -3*hn-h^2*hk2
    linarith
  have hsq : k*h < t+L := by
    by_contra! hzBad
    have hkH : 0 < k*h := mul_pos (by linarith) hh0
    nlinarith [mul_nonneg (sub_nonneg.mpr hzBad) (show 0 ≤ k*h+(t+L) by linarith)]
  have hy : 0 ≤ k*h-L := by linarith
  have hbound : (2*((k*h-L)/2))^2<t^2 := by
    nlinarith [mul_pos (show 0<t-(k*h-L) by linarith)
      (show 0<t+(k*h-L) by linarith)]
  exact ⟨hxl,hyl,hnorm,hnorm',hbound⟩

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.same_half_circle_dot_ge_mix
#print axioms BlueP132ArcKernel.same_half_circle_dist_endpoint_bound
#print axioms BlueP132ArcKernel.three_lens_corner_coordinates

namespace BlueP132ArcKernel

def InLens (t h L x y : ℝ) : Prop :=
  sqNorm x y ≤ t^2 ∧ sqDist h L x y ≤ t^2 ∧ sqDist h (-L) x y ≤ t^2

structure AnchorHyp (t h L k : ℝ) : Prop where
  ht : 0 < t
  hL : 0 < L
  hh : L ≤ h
  hwide : t < 2*L
  hn : h^2+L^2=t^2
  hk : 1 < k
  hk2 : k^2=3

theorem sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a^2 ≤ b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]

theorem sq_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a^2 < b^2 := by
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]

private theorem lens_pos_and_y
    {t h L k x y : ℝ} (g : AnchorHyp t h L k)
    (hx : InLens t h L x y) : 0 ≤ x ∧ -L ≤ y ∧ y ≤ L := by
  obtain ⟨hz,ha,hb⟩ := hx
  unfold sqNorm at hz
  unfold sqDist at ha hb
  have hh : 0 < h := lt_of_lt_of_le g.hL g.hh
  have hmul : 0 ≤ 2*h*x := by nlinarith [g.hn,sq_nonneg x,sq_nonneg y]
  have hx : 0 ≤ x := by
    by_contra! hn
    have he := mul_neg_of_pos_of_neg (show 0 < 2*h by linarith) hn
    linarith
  have hYL : (y+L)^2 ≤ t^2 := by nlinarith [sq_nonneg (h-x)]
  have hYR : (L-y)^2 ≤ t^2 := by nlinarith [sq_nonneg (h-x)]
  constructor
  · exact hx
  constructor
  · by_contra! hn
    have he := sq_strict g.ht.le (show t < L-y by linarith [g.hwide])
    linarith
  · by_contra! hn
    have he := sq_strict g.ht.le (show t < y+L by linarith [g.hwide])
    linarith

private theorem lens_reflect {t h L x y : ℝ} (H : InLens t h L x y) :
    InLens t h L x (-y) := by
  obtain ⟨h₀,h₁,h₂⟩ := H
  unfold InLens sqNorm sqDist at *
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem corner_package {t h L k : ℝ} (g : AnchorHyp t h L k) :
    let X := (h+k*L)/2
    let Y := (k*h-L)/2
    0 < X ∧ 0 < Y ∧ h < X ∧
      X^2+Y^2=t^2 ∧ (X-h)^2+(Y+L)^2=t^2 ∧
      2*h*X-2*L*Y=t^2 ∧ (2*Y)^2<t^2 := by
  dsimp only
  obtain ⟨hX,hY,hNorm,hA,hShort⟩ :=
    three_lens_corner_coordinates t h L k g.ht g.hL g.hh g.hwide g.hn g.hk g.hk2
  have hA' : (((h+k*L)/2)-h)^2+((k*h-L)/2+L)^2=t^2 := by
    nlinarith [hA]
  have hhh : h < k*L := by
    have hSq : h^2 < (k*L)^2 := by
      have hp := mul_pos (show 0 < 2*L-t by linarith [g.hwide])
        (show 0 < 2*L+t by linarith [g.hL,g.ht])
      have he : (k*L)^2-h^2=4*L^2-t^2 := by
        linear_combination L^2*g.hk2-g.hn
      linarith
    by_contra! hbad
    have hkL : 0 ≤ k*L := mul_nonneg (by linarith [g.hk]) g.hL.le
    have he := sq_mono hkL hbad
    linarith
  have hDot : 2*h*((h+k*L)/2)-2*L*((k*h-L)/2)=t^2 := by
    linear_combination g.hn
  exact ⟨hX,hY,by linarith,hNorm,hA',hDot,hShort⟩

/-- Halves of the exact normalized 3-disc lens admit a vertical cap point.
This replaces boundary/angle compactness by explicit square roots. -/
private theorem lower_cap
    {t h L k x y : ℝ} (g : AnchorHyp t h L k)
    (H : InLens t h L x y) :
    ∃ R : ℝ, 0 ≤ R ∧ -R ≤ y ∧ y ≤ R ∧
      InLens t h L x (-R) ∧
      (x^2+R^2=t^2 ∨ (x-h)^2+(R+L)^2=t^2) := by
  obtain ⟨hz,ha,hb⟩ := H
  unfold sqNorm at hz
  unfold sqDist at ha hb
  have hz0 : 0 ≤ t^2-x^2 := by nlinarith [sq_nonneg y]
  have ha0 : 0 ≤ t^2-(x-h)^2 := by nlinarith [sq_nonneg (y-L)]
  let P := Real.sqrt (t^2-x^2)
  let Q := Real.sqrt (t^2-(x-h)^2)
  have hp0 : 0 ≤ P := Real.sqrt_nonneg _
  have hq0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hp : P^2=t^2-x^2 := Real.sq_sqrt hz0
  have hq : Q^2=t^2-(x-h)^2 := Real.sq_sqrt ha0
  have hpy : -P ≤ y ∧ y ≤ P := by
    constructor
    · by_contra! hn
      have he := sq_strict hp0 (show P < -y by linarith)
      nlinarith
    · by_contra! hn
      have he := sq_strict hp0 hn
      nlinarith
  have hqy : -Q+L ≤ y ∧ y ≤ Q-L := by
    constructor
    · by_contra! hn
      have he := sq_strict hq0 (show Q < L-y by linarith)
      nlinarith
    · by_contra! hn
      have he := sq_strict hq0 (show Q < L+y by linarith)
      nlinarith
  let R := min P (Q-L)
  have hr0 : 0 ≤ R := le_min hp0 (by linarith [hqy.1,hqy.2])
  have hr1 : R ≤ P := min_le_left _ _
  have hr2 : R ≤ Q-L := min_le_right _ _
  have hrY : -R ≤ y ∧ y ≤ R := by
    constructor
    · have he : -y ≤ R := le_min (by linarith [hpy.1]) (by linarith [hqy.1])
      linarith
    · exact le_min hpy.2 hqy.2
  have hZ' : x^2+R^2≤t^2 := by nlinarith [sq_mono hr0 hr1]
  have hA' : (x-h)^2+(R+L)^2≤t^2 := by
    nlinarith [sq_mono (show 0 ≤ R+L by linarith [g.hL]) (show R+L≤Q by linarith)]
  have hB' : (x-h)^2+(L-R)^2≤t^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 4*L by linarith [g.hL]) hr0]
  have hK : InLens t h L x (-R) := by
    unfold InLens sqNorm sqDist
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  have he : x^2+R^2=t^2 ∨ (x-h)^2+(R+L)^2=t^2 := by
    rcases le_total P (Q-L) with ha | hb
    · left
      have he : R=P := min_eq_left ha
      rw [he]
      linarith
    · right
      have he : R=Q-L := min_eq_right hb
      rw [he]
      nlinarith
  exact ⟨R,hr0,hrY.1,hrY.2,hK,he⟩

end BlueP132ArcKernel

namespace BlueP132ArcKernel

private theorem cap_on_arc_ep
    {t h L k px py x R M : ℝ} (g : AnchorHyp t h L k)
    (hp : InLens t h L px py) (hR : 0 ≤ R)
    (hq : InLens t h L x (-R))
    (hE : x^2+R^2=t^2 ∨ (x-h)^2+(R+L)^2=t^2)
    (h0 : sqDist px py 0 0 ≤ M)
    (hminus : sqDist px py ((h+k*L)/2) (-((k*h-L)/2)) ≤ M)
    (hplus : sqDist px py ((h+k*L)/2) ((k*h-L)/2) ≤ M) :
    sqDist px py x (-R) ≤ M := by
  let X := (h+k*L)/2
  let Y := (k*h-L)/2
  have hXpack : 0 < X ∧ 0 < Y ∧ h < X ∧
      X^2+Y^2=t^2 ∧ (X-h)^2+(Y+L)^2=t^2 ∧
      2*h*X-2*L*Y=t^2 ∧ (2*Y)^2<t^2 := corner_package g
  obtain ⟨hX,hY,hhX,hn,ha,hdot,_⟩ := hXpack
  have hh := lt_of_lt_of_le g.hL g.hh
  have hpx := (lens_pos_and_y g hp).1
  have hpy := (lens_pos_and_y g hp).2.2
  have hx := (lens_pos_and_y g hq).1
  obtain ⟨hzq,haq,_⟩ := hq
  unfold sqNorm at hzq
  unfold sqDist at haq
  rcases hE with hOnZ | hOnA
  · have hRY : R ≤ Y := by
      by_contra! hbig
      have hRsq := sq_strict hY.le hbig
      have hxX : x < X := by
        by_contra! hbad
        have hxsq := sq_mono hX.le hbad
        linarith
      have hcap : t^2 ≤ 2*h*x-2*L*R := by nlinarith only [haq,hOnZ,g.hn]
      have h₁ := mul_pos hh (show 0 < X-x by linarith)
      have h₂ := mul_pos g.hL (show 0 < R-Y by linarith)
      nlinarith only [hcap,hdot,h₁,h₂]
    let B := (Y-R)/(2*Y)
    let A := 1-B
    have hY2 : 0 < 2*Y := by linarith
    have hB : 0 ≤ B := div_nonneg (by linarith) hY2.le
    have hB1 : B ≤ 1 := (div_le_iff₀ hY2).mpr (by linarith)
    have hA : 0 ≤ A := sub_nonneg.mpr hB1
    have hAB : A+B=1 := by dsimp [A]; ring
    have hmul : B*(2*Y)=Y-R := div_mul_cancel₀ _ hY2.ne'
    have hW : -R=A*(-Y)+B*Y := by dsimp [A]; linear_combination -hmul
    have hf := same_half_circle_dist_endpoint_bound t M
      (-Y) X Y X (-R) x py px A B hA hB hAB
      (by unfold sqNorm; linear_combination hn)
      (by unfold sqNorm; linear_combination hn)
      (by unfold sqNorm; linear_combination hOnZ)
      hW hX.le hX.le hx hpx
      (by change sqDist px py X (-Y) ≤ M at hminus; unfold sqDist at hminus ⊢; nlinarith only [hminus])
      (by change sqDist px py X Y ≤ M at hplus; unfold sqDist at hplus ⊢; nlinarith only [hplus])
    unfold sqDist at hf ⊢
    nlinarith only [hf]
  · have hxX : x ≤ X := by
      by_contra! hbig
      have hXs := sq_strict (show 0 ≤ X-h by linarith) (show X-h<x-h by linarith)
      have hRY : R < Y := by
        by_contra! hn
        have hYs := sq_mono (show 0 ≤ Y+L by linarith [g.hL]) (show Y+L≤R+L by linarith)
        linarith
      have hcap : 2*h*x-2*L*R ≤ t^2 := by nlinarith only [hOnA,hzq,g.hn]
      have h₁ := mul_pos hh (show 0 < x-X by linarith)
      have h₂ := mul_pos g.hL (show 0 < Y-R by linarith)
      nlinarith only [hcap,hdot,h₁,h₂]
    let B := x/X
    let A := 1-B
    have hB : 0 ≤ B := div_nonneg hx hX.le
    have hB1 : B ≤ 1 := (div_le_iff₀ hX).mpr (by linarith)
    have hA : 0 ≤ A := sub_nonneg.mpr hB1
    have hAB : A+B=1 := by dsimp [A]; ring
    have hmul : B*X=x := div_mul_cancel₀ _ hX.ne'
    have hW : x-h=A*(-h)+B*(X-h) := by dsimp [A]; linear_combination -hmul
    have hf := same_half_circle_dist_endpoint_bound t M
      (-h) L (X-h) (Y+L) (x-h) (R+L) (px-h) (L-py) A B hA hB hAB
      (by unfold sqNorm; linear_combination g.hn)
      ha hOnA hW g.hL.le
      (by linarith [g.hL]) (by linarith [g.hL]) (by linarith)
      (by unfold sqDist at h0 ⊢; nlinarith only [h0])
      (by change sqDist px py X (-Y) ≤ M at hminus; unfold sqDist at hminus ⊢; nlinarith only [hminus])
    unfold sqDist at hf ⊢
    nlinarith only [hf]

private theorem lens_endpoint_bound_nonneg_y
    {t h L k px py x y M : ℝ} (g : AnchorHyp t h L k)
    (hp : InLens t h L px py) (hpy : 0 ≤ py)
    (hq : InLens t h L x y)
    (h0 : sqDist px py 0 0 ≤ M)
    (hminus : sqDist px py ((h+k*L)/2) (-((k*h-L)/2)) ≤ M)
    (hplus : sqDist px py ((h+k*L)/2) ((k*h-L)/2) ≤ M) :
    sqDist px py x y ≤ M := by
  obtain ⟨R,hR,hl,hr,hK,hE⟩ := lower_cap g hq
  have hh := cap_on_arc_ep g hp hR hK hE h0 hminus hplus
  have hm := mul_nonneg (show 0 ≤ R+y by linarith) (show 0 ≤ 2*py+R-y by linarith)
  unfold sqDist at hh ⊢
  nlinarith

theorem lens_endpoint_bound
    {t h L k px py x y M : ℝ} (g : AnchorHyp t h L k)
    (hp : InLens t h L px py) (hq : InLens t h L x y)
    (h0 : sqDist px py 0 0 ≤ M)
    (hminus : sqDist px py ((h+k*L)/2) (-((k*h-L)/2)) ≤ M)
    (hplus : sqDist px py ((h+k*L)/2) ((k*h-L)/2) ≤ M) :
    sqDist px py x y ≤ M := by
  by_cases hpy : 0 ≤ py
  · exact lens_endpoint_bound_nonneg_y g hp hpy hq h0 hminus hplus
  · have hh := lens_endpoint_bound_nonneg_y g (lens_reflect hp) (show 0 ≤ -py by linarith)
        (lens_reflect hq) (by unfold sqDist at *; nlinarith [h0])
        (by unfold sqDist at *; nlinarith [hplus])
        (by unfold sqDist at *; nlinarith [hminus])
    unfold sqDist at hh ⊢
    nlinarith

/-- Complete Euclidean-coordinate upper diameter of the common t-lens
about the center and the two upper/lower wide-chord anchors. -/
theorem three_anchor_lens_diameter
    {t h L k px py x y : ℝ} (g : AnchorHyp t h L k)
    (hp : InLens t h L px py) (hq : InLens t h L x y) :
    sqDist px py x y ≤ t^2 := by
  let X := (h+k*L)/2
  let Y := (k*h-L)/2
  have hXpack : 0 < X ∧ 0 < Y ∧ h < X ∧
      X^2+Y^2=t^2 ∧ (X-h)^2+(Y+L)^2=t^2 ∧
      2*h*X-2*L*Y=t^2 ∧ (2*Y)^2<t^2 := corner_package g
  obtain ⟨hX,hY,_,hn,ha,_,hShort⟩ := hXpack
  have hL : InLens t h L X (-Y) := by
    unfold InLens sqNorm sqDist
    refine ⟨by nlinarith,by nlinarith,?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 4*L by linarith [g.hL]) hY.le]
  have hR : InLens t h L X Y := by simpa using lens_reflect hL
  have h₀ : sqDist px py 0 0 ≤ t^2 := by
    have hp' := hp.1
    unfold sqDist sqNorm at *
    nlinarith
  have hl : sqDist X (-Y) px py ≤ t^2 := by
    apply lens_endpoint_bound g hL hp
    · unfold sqDist; nlinarith
    · change sqDist X (-Y) X (-Y) ≤ t^2
      unfold sqDist; nlinarith
    · change sqDist X (-Y) X Y ≤ t^2
      unfold sqDist; nlinarith
  have hr : sqDist X Y px py ≤ t^2 := by
    apply lens_endpoint_bound g hR hp
    · unfold sqDist; nlinarith
    · change sqDist X Y X (-Y) ≤ t^2
      unfold sqDist; nlinarith
    · change sqDist X Y X Y ≤ t^2
      unfold sqDist; nlinarith
  apply lens_endpoint_bound g hp hq h₀
  · change sqDist px py X (-Y) ≤ t^2
    unfold sqDist at *
    nlinarith
  · change sqDist px py X Y ≤ t^2
    unfold sqDist at *
    nlinarith

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.lens_endpoint_bound
#print axioms BlueP132ArcKernel.three_anchor_lens_diameter

/- Place after the declarations of BlueP132BFrame and the existing
   checked BlueP132ArcKernel (Hoist their imports, avoid old duplicates).
   Offline adapter DRAFT, not Lean checked. -/
namespace BlueP132BFrame
open BlueP132ArcKernel

theorem into_three_disc_kernel {z a b : Plane} {D t : ℝ}
    (F : AnchorFrame z a b D t) {p : Plane}
    (hz : dist p z ≤ t) (ha : dist p a ≤ t) (hb : dist p b ≤ t) :
    InLens t F.h (D/2) (lensX F p) (lensY F p) := by
  obtain ⟨hxz,hyz⟩ := lens_center_z F
  obtain ⟨hxa,hya⟩ := lens_center_a F
  obtain ⟨hxb,hyb⟩ := lens_center_b F
  have ez := lens_metric F p z
  rw [hxz,hyz] at ez
  have ea := lens_metric F a p
  rw [hxa,hya,dist_comm a p] at ea
  have eb := lens_metric F b p
  rw [hxb,hyb,dist_comm b p] at eb
  unfold InLens
  refine ⟨?_,?_,?_⟩
  · simpa only [BlueP132ArcKernel.sqNorm, Sq, sub_zero] using
      ez.trans_le (sq_le_of_dist_le hz)
  · exact ea.trans_le (sq_le_of_dist_le ha)
  · exact eb.trans_le (sq_le_of_dist_le hb)

theorem normalization_three_disc_bound {z a b p q : Plane} {D t : ℝ}
    (hD : 0 < D) (ht : 0 < t) (htD : t < D)
    (hza : dist z a = t) (hzb : dist z b = t) (hab : dist a b = D)
    (hwide : D^2 ≤ 2*t^2)
    (hpz : dist p z ≤ t) (hpa : dist p a ≤ t) (hpb : dist p b ≤ t)
    (hqz : dist q z ≤ t) (hqa : dist q a ≤ t) (hqb : dist q b ≤ t) :
    dist p q ≤ t := by
  let F := make z a b D t hD hza hzb hab hwide
  have hk2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk : 1 < Real.sqrt 3 := by
    by_contra! hh
    have hm : 0 ≤ (1-Real.sqrt 3)*(1+Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr hh) (by linarith [Real.sqrt_nonneg 3])
    nlinarith only [hk2,hm]
  have H : AnchorHyp t F.h (D/2) (Real.sqrt 3) := by
    refine ⟨ht, by linarith only [hD], F.height_ge, by linarith only [htD], ?_, hk, hk2⟩
    nlinarith only [F.height_sq]
  have Hpq := three_anchor_lens_diameter H
    (into_three_disc_kernel F hpz hpa hpb) (into_three_disc_kernel F hqz hqa hqb)
  apply dist_le_of_sq_le ht.le
  calc
    dist p q ^ 2 = Sq (lensX F p) (lensY F p) (lensX F q) (lensY F q) :=
      (lens_metric F p q).symm
    _ ≤ t^2 := Hpq

end BlueP132BFrame

/- Thin link to the current frozen assembler. Place after its imported
   declarations and BlueP132BFrame.normalization_three_disc_bound.
   Offline draft, not compiled. -/
namespace BlueP132V1Assembly
theorem positive_radius {A : Finset Plane} {d : ℝ}
    (hd : d ∈ radii A) : 0 < d := by
  unfold radii at hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  have hne : p.1 ≠ p.2 := by
    have h := Finset.mem_offDiag.mp hp
    exact h.2.2
  exact dist_pos.mpr hne

theorem Geometry.three_anchor_lens_le
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a ≤ t) (hpb : dist p b ≤ t)
    (hqa : dist q a ≤ t) (hqb : dist q b ≤ t) :
    dist p q ≤ t :=
  BlueP132BFrame.normalization_three_disc_bound
    (positive_radius G.diam_mem) (positive_radius G.third_mem)
    (lt_trans G.third_lt G.blue_lt) G.za G.zb G.ab G.wide
    (G.no_escape p hp) hpa hpb (G.no_escape q hq) hqa hqb

end BlueP132V1Assembly

#print axioms BlueP132BFrame.make
#print axioms BlueP132BFrame.normalization_three_disc_bound
#print axioms BlueP132V1Assembly.Geometry.three_anchor_lens_le


open scoped BigOperators
namespace BlueP132Ledger
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Charge each neighbor beyond the first to the unordered pair consisting of
    the chosen first neighbor and that neighbor. No two rows may reuse a pair. -/
theorem excess_le_pair_slots_with_pivot (Y : Finset α) (N : α → Finset β)
    (P : Finset (Finset β)) (pivot : α → β)
    (hpivot : ∀ q ∈ Y, (N q).Nonempty → pivot q ∈ N q)
    (hslots : ∀ q ∈ Y, ∀ v ∈ N q, v ≠ pivot q →
      ({pivot q,v} : Finset β) ∈ P)
    (hunique : ∀ q ∈ Y, ∀ r ∈ Y, ∀ u ∈ N q, ∀ v ∈ N q,
      u ≠ v → u ∈ N r → v ∈ N r → q = r) :
    (∑ q ∈ Y, ((N q).card - 1)) ≤ P.card := by
  let E := Y.sigma (fun q => (N q).erase (pivot q))
  let f : (_ : α) × β → Finset β := fun p => {pivot p.1, p.2}
  have hcard : E.card = ∑ q ∈ Y, ((N q).card - 1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hn : (N q).Nonempty
    · exact Finset.card_erase_of_mem (hpivot q hq hn)
    · have he : N q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    change x ∈ E at hx
    obtain ⟨hq,hx'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx'
    exact hslots x.1 hq _ hm hne
  · rintro ⟨q,u⟩ ha ⟨r,v⟩ hb heq
    change (⟨q,u⟩ : (_ : α) × β) ∈ E at ha
    change (⟨r,v⟩ : (_ : α) × β) ∈ E at hb
    obtain ⟨hq,hu⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hr,hv⟩ := Finset.mem_sigma.mp hb
    obtain ⟨hun,hum⟩ := Finset.mem_erase.mp hu
    obtain ⟨hvn,hvm⟩ := Finset.mem_erase.mp hv
    have hqp : pivot q ∈ N q := hpivot q hq ⟨u,hum⟩
    have hrp : pivot r ∈ N r := hpivot r hr ⟨v,hvm⟩
    change ({pivot q,u} : Finset β) = {pivot r,v} at heq
    have hcross : ∀ w ∈ ({pivot q,u} : Finset β), w ∈ N r := by
      intro w hw
      rw [heq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · exact h ▸ hrp
      · exact h ▸ hvm
    have hqr : q = r :=
      hunique q hq r hr _ hqp _ hum hun.symm
        (hcross _ (by simp)) (hcross _ (by simp))
    subst r
    have hm : u ∈ ({pivot q,v} : Finset β) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hh | huv
    · exact (hun hh).elim
    · subst v; rfl

theorem excess_le_pair_slots (Y : Finset α) (N : α → Finset β)
    (P : Finset (Finset β)) (pivot : α → β)
    (hpivot : ∀ q ∈ Y, (N q).Nonempty → pivot q ∈ N q)
    (hslots : ∀ q ∈ Y, ∀ u ∈ N q, ∀ v ∈ N q, u ≠ v →
      ({u,v} : Finset β) ∈ P)
    (hunique : ∀ q ∈ Y, ∀ r ∈ Y, ∀ u ∈ N q, ∀ v ∈ N q,
      u ≠ v → u ∈ N r → v ∈ N r → q = r) :
    (∑ q ∈ Y, ((N q).card - 1)) ≤ P.card :=
  excess_le_pair_slots_with_pivot Y N P pivot hpivot
    (fun q hq v hv hn => hslots q hq _ (hpivot q hq ⟨v,hv⟩) v hv hn.symm) hunique

/-- A row with three specified contacts occupies three possible pairs, but
    the chosen pivot charges only two. The remaining pair cannot be reused. -/
theorem excess_le_pair_slots_save_one (Y : Finset α) (N : α → Finset β)
    (P : Finset (Finset β)) (q0 : α) (hq0 : q0 ∈ Y) {a b c : β}
    (ha : a ∈ N q0) (hb : b ∈ N q0) (hc : c ∈ N q0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hslots : ∀ q ∈ Y, ∀ u ∈ N q, ∀ v ∈ N q, u ≠ v →
      ({u,v} : Finset β) ∈ P)
    (hunique : ∀ q ∈ Y, ∀ r ∈ Y, ∀ u ∈ N q, ∀ v ∈ N q,
      u ≠ v → u ∈ N r → v ∈ N r → q = r) :
    (∑ q ∈ Y, ((N q).card - 1)) ≤ P.card - 1 := by
  classical
  let pivot : α → β := fun q => if q = q0 then a
    else if hn : (N q).Nonempty then Classical.choose hn else a
  have hpivot : ∀ q ∈ Y, (N q).Nonempty → pivot q ∈ N q := by
    intro q _ hn
    by_cases hq : q = q0
    · subst q
      simpa [pivot] using ha
    · simpa only [pivot, ite_eq_right hq, dite_eq_left hn] using Classical.choose_spec hn
  have hmarked : ({b,c} : Finset β) ∈ P := hslots q0 hq0 b hb c hc hbc
  rw [← Finset.card_erase_of_mem hmarked]
  apply excess_le_pair_slots_with_pivot Y N _ pivot hpivot
  · intro q hq v hv hne
    have hp := hpivot q hq ⟨v,hv⟩
    refine Finset.mem_erase.mpr ⟨?_, hslots q hq _ hp v hv hne.symm⟩
    intro he
    have hmem : ∀ w ∈ ({b,c} : Finset β), w ∈ N q := by
      intro w hw
      rw [← he] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · exact h ▸ hp
      · exact h ▸ hv
    have hh := hunique q0 hq0 q hq b hb c hc hbc (hmem b (by simp)) (hmem c (by simp))
    subst q
    have ha' : a ∈ ({b,c} : Finset β) := by
      rw [← he]
      simp [pivot]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    exact ha'.elim hab hac
  · exact hunique

/-- An isolated outside vertex saves one unit from the ordinary one-edge allowance. -/
theorem edge_sum_le_slots (Y : Finset α) (N : α → Finset β)
    (z : α) (hz : z ∈ Y) (hzN : N z = ∅) (s : ℕ)
    (hexcess : (∑ q ∈ Y, ((N q).card - 1)) ≤ s) :
    (∑ q ∈ Y, (N q).card) ≤ Y.card - 1 + s := by
  have h1 : (∑ q ∈ Y.erase z, (N q).card) = ∑ q ∈ Y, (N q).card := by
    simpa [hzN] using Finset.sum_erase_add Y (fun q => (N q).card) hz
  have h2 : (∑ q ∈ Y.erase z, ((N q).card - 1)) = ∑ q ∈ Y, ((N q).card - 1) := by
    simpa [hzN] using Finset.sum_erase_add Y (fun q => (N q).card - 1) hz
  rw [← h1]
  calc
    _ ≤ ∑ q ∈ Y.erase z, (1 + ((N q).card - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      omega
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hz, h2]
      omega

#print axioms excess_le_pair_slots
#print axioms excess_le_pair_slots_save_one
#print axioms edge_sum_le_slots
end BlueP132Ledger


-- Append after the local Plane and squared-distance coordinate bridge, or test
-- the scalar lemmas alone with Mathlib.Tactic.LinearCombination/Ring/Linarith.
namespace BlueP132NoBlueC4

def sq (x y u v : ℝ) : ℝ := (x-u)^2+(y-v)^2

private theorem perpendicular_pair_forces_zero
    (a b c d e f : ℝ)
    (ha : a^2+b^2 ≠ 0) (hc : c^2+d^2 ≠ 0)
    (hab : a*c+b*d=0) (hae : a*e+b*f=0) (hce : c*e+d*f=0) :
    e=0 ∧ f=0 := by
  have hdet : a*d-b*c ≠ 0 := by
    intro hd
    have hzero : (a^2+b^2)*(c^2+d^2)=0 := by
      calc
        (a^2+b^2)*(c^2+d^2) = (a*c+b*d)^2+(a*d-b*c)^2 := by ring
        _ = 0 := by rw [hab,hd]; norm_num
    exact (mul_ne_zero ha hc) hzero
  have hde : (a*d-b*c)*e=0 := by
    linear_combination d * hae - b * hce
  have hdf : (a*d-b*c)*f=0 := by
    linear_combination a * hce - c * hae
  exact ⟨(mul_eq_zero.mp hde).resolve_left hdet, (mul_eq_zero.mp hdf).resolve_left hdet⟩

theorem equal_sides_diagonals_sq
    (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ m : ℝ)
    (h01 : sq x₀ y₀ x₁ y₁=m) (h12 : sq x₁ y₁ x₂ y₂=m)
    (h23 : sq x₂ y₂ x₃ y₃=m) (h30 : sq x₃ y₃ x₀ y₀=m)
    (h02 : sq x₀ y₀ x₂ y₂ ≠ 0) (h13 : sq x₁ y₁ x₃ y₃ ≠ 0) :
    sq x₀ y₀ x₂ y₂+sq x₁ y₁ x₃ y₃=4*m := by
  unfold sq at *
  have hXY2 : 2*((x₀-x₂)*(x₁-x₃)+(y₀-y₂)*(y₁-y₃))=0 := by
    linear_combination h30 - h01 + h12 - h23
  have hXZ2 : 2*((x₀-x₂)*(x₀+x₂-x₁-x₃)+(y₀-y₂)*(y₀+y₂-y₁-y₃))=0 := by
    linear_combination h01 + h30 - h12 - h23
  have hYZ2 : 2*((x₁-x₃)*(x₀+x₂-x₁-x₃)+(y₁-y₃)*(y₀+y₂-y₁-y₃))=0 := by
    linear_combination h30 + h23 - h01 - h12
  have hXY : (x₀-x₂)*(x₁-x₃)+(y₀-y₂)*(y₁-y₃)=0 := by
    exact (mul_eq_zero.mp hXY2).resolve_left (by norm_num)
  have hXZ : (x₀-x₂)*(x₀+x₂-x₁-x₃)+(y₀-y₂)*(y₀+y₂-y₁-y₃)=0 := by
    exact (mul_eq_zero.mp hXZ2).resolve_left (by norm_num)
  have hYZ : (x₁-x₃)*(x₀+x₂-x₁-x₃)+(y₁-y₃)*(y₀+y₂-y₁-y₃)=0 := by
    exact (mul_eq_zero.mp hYZ2).resolve_left (by norm_num)
  obtain ⟨hx,hy⟩ := perpendicular_pair_forces_zero
    (x₀-x₂) (y₀-y₂) (x₁-x₃) (y₁-y₃) (x₀+x₂-x₁-x₃) (y₀+y₂-y₁-y₃)
    h02 h13 hXY hXZ hYZ
  have hsum :
      ((x₀-x₂)^2+(y₀-y₂)^2)+((x₁-x₃)^2+(y₁-y₃)^2)+
        ((x₀+x₂-x₁-x₃)^2+(y₀+y₂-y₁-y₃)^2) =
      ((x₀-x₁)^2+(y₀-y₁)^2)+((x₁-x₂)^2+(y₁-y₂)^2)+
        ((x₂-x₃)^2+(y₂-y₃)^2)+((x₃-x₀)^2+(y₃-y₀)^2) := by ring
  rw [hx,hy,h01,h12,h23,h30] at hsum
  linear_combination hsum

/-- Coordinate bridge only; use the local Plane alias for P.  The original_sq
    orientation determines whether the application supplies hdist or its symm. -/
theorem no_blue_c4_of_sq {P : Type*} [MetricSpace P]
    (X Y : P → ℝ) (hdist : ∀ u v : P, dist u v ^ 2 = sq (X u) (Y u) (X v) (Y v))
    (p q r w : P) (S D : ℝ)
    (hp : p ≠ r) (hq : q ≠ w)
    (h01 : dist p q = S) (h12 : dist q r = S)
    (h23 : dist r w = S) (h30 : dist w p = S)
    (h02 : dist p r ≤ D) (h13 : dist q w ≤ D)
    (hgap : D^2 < 2*S^2) : False := by
  have hh01 : sq (X p) (Y p) (X q) (Y q) = S^2 := by rw [← hdist p q, h01]
  have hh12 : sq (X q) (Y q) (X r) (Y r) = S^2 := by rw [← hdist q r, h12]
  have hh23 : sq (X r) (Y r) (X w) (Y w) = S^2 := by rw [← hdist r w, h23]
  have hh30 : sq (X w) (Y w) (X p) (Y p) = S^2 := by rw [← hdist w p, h30]
  have hpr : sq (X p) (Y p) (X r) (Y r) ≠ 0 := by
    rw [← hdist p r]
    exact pow_ne_zero _ (ne_of_gt (dist_pos.mpr hp))
  have hqw : sq (X q) (Y q) (X w) (Y w) ≠ 0 := by
    rw [← hdist q w]
    exact pow_ne_zero _ (ne_of_gt (dist_pos.mpr hq))
  have hd := equal_sides_diagonals_sq
    (X p) (Y p) (X q) (Y q) (X r) (Y r) (X w) (Y w) (S^2)
      hh01 hh12 hh23 hh30 hpr hqw
  rw [← hdist p r,← hdist q w] at hd
  have hD0 : 0 ≤ D := (dist_nonneg : 0 ≤ dist p r).trans h02
  have hprA := mul_le_mul h02 h02 (dist_nonneg : 0 ≤ dist p r) hD0
  have hqwA := mul_le_mul h13 h13 (dist_nonneg : 0 ≤ dist q w) hD0
  nlinarith only [hd,hprA,hqwA,hgap]

end BlueP132NoBlueC4

namespace BlueP132BFrame

theorem no_blue_C4 (p q r w : Plane) (S D : ℝ) (hp : p ≠ r) (hq : q ≠ w)
    (h01 : dist p q = S) (h12 : dist q r = S)
    (h23 : dist r w = S) (h30 : dist w p = S)
    (h02 : dist p r ≤ D) (h13 : dist q w ≤ D) (hgap : D^2 < 2*S^2) : False :=
  BlueP132NoBlueC4.no_blue_c4_of_sq (P:=Plane) (fun v => v 0) (fun v => v 1)
    (fun u v => (original_sq u v).symm)
    p q r w S D hp hq h01 h12 h23 h30 h02 h13 hgap

end BlueP132BFrame

#print axioms BlueP132BFrame.no_blue_C4

namespace BlueP132V1Assembly
open scoped Classical BigOperators

noncomputable def neighborsAt (T : Finset Plane) (s : ℝ) (q : Plane) : Finset Plane :=
  T.filter (fun u => dist q u = s)

theorem pair_len_le {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    dist p q ≤ D := by
  apply G.diam_max
  exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩, rfl⟩

theorem neighbor_pairs_unique {A T Y : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hT : T ⊆ A) (hY : Y ⊆ A)
    {q r u v : Plane} (hq : q ∈ Y) (hr : r ∈ Y)
    (huq : u ∈ neighborsAt T s q) (hvq : v ∈ neighborsAt T s q)
    (hne : u ≠ v)
    (hur : u ∈ neighborsAt T s r) (hvr : v ∈ neighborsAt T s r) :
    q = r := by
  by_contra hqr
  obtain ⟨hu,huq'⟩ := Finset.mem_filter.mp huq
  obtain ⟨hv,hvq'⟩ := Finset.mem_filter.mp hvq
  obtain ⟨_,hur'⟩ := Finset.mem_filter.mp hur
  obtain ⟨_,hvr'⟩ := Finset.mem_filter.mp hvr
  have ht : 0 < t := positive_radius G.third_mem
  have hmul : 0 < (s-t)*(s+t) :=
    mul_pos (sub_pos.mpr G.third_lt) (by linarith only [G.third_lt, ht])
  have hgap : D^2 < 2*s^2 := by nlinarith only [G.wide, hmul]
  exact BlueP132BFrame.no_blue_C4 q u r v s D hqr hne huq'
    ((dist_comm u r).trans hur') hvr' ((dist_comm v q).trans hvq')
    (pair_len_le G (hY hq) (hY hr) hqr) (pair_len_le G (hT hu) (hT hv) hne) hgap

private theorem anchor_no_blue {A T : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hT : T ⊆ A) : neighborsAt T s z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  have hh := G.no_escape p (hT hp)
  rw [dist_comm p z,he] at hh
  exact (not_le_of_gt G.third_lt) hh

/-- Bound total blue incidences from outside to core from the allowable
    unordered neighbor pairs, with the unused incidence at the anchor z. -/
theorem geometry_sum_le_card_slots {A T Y : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hT : T ⊆ A) (hY : Y ⊆ A) (hz : z ∈ Y)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ Y, ∀ u ∈ neighborsAt T s q, ∀ v ∈ neighborsAt T s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P) :
    (∑ q ∈ Y, (neighborsAt T s q).card) ≤ Y.card - 1 + P.card := by
  classical
  let pivot : Plane → Plane := fun q =>
    if hn : (neighborsAt T s q).Nonempty then Classical.choose hn else 0
  apply BlueP132Ledger.edge_sum_le_slots Y (neighborsAt T s) z hz (anchor_no_blue G hT)
  apply BlueP132Ledger.excess_le_pair_slots Y (neighborsAt T s) P pivot
  · intro q hq hn
    simpa only [pivot, dite_eq_left hn] using Classical.choose_spec hn
  · exact hslots
  · intro q hq r hr u hu v hv hne hru hrv
    exact neighbor_pairs_unique G hT hY hq hr hu hv hne hru hrv

theorem geometry_sum_le_card_slots_save_one
    {A T Y : Finset Plane} {D s t : ℝ} {z a b q0 w₁ w₂ w₃ : Plane}
    (G : Geometry A D s t z a b) (hT : T ⊆ A) (hY : Y ⊆ A) (hz : z ∈ Y)
    (hq0 : q0 ∈ Y) (h₁ : w₁ ∈ neighborsAt T s q0) (h₂ : w₂ ∈ neighborsAt T s q0)
    (h₃ : w₃ ∈ neighborsAt T s q0) (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₂₃ : w₂ ≠ w₃)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ Y, ∀ u ∈ neighborsAt T s q, ∀ v ∈ neighborsAt T s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P) :
    (∑ q ∈ Y, (neighborsAt T s q).card) ≤ Y.card - 1 + (P.card - 1) := by
  apply BlueP132Ledger.edge_sum_le_slots Y (neighborsAt T s) z hz (anchor_no_blue G hT)
  apply BlueP132Ledger.excess_le_pair_slots_save_one Y (neighborsAt T s) P q0 hq0
    h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hslots
  intro q hq r hr u hu v hv hne hru hrv
  exact neighbor_pairs_unique G hT hY hq hr hu hv hne hru hrv

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.neighbor_pairs_unique
#print axioms BlueP132V1Assembly.geometry_sum_le_card_slots
#print axioms BlueP132V1Assembly.geometry_sum_le_card_slots_save_one

namespace BlueP132V1Assembly
open scoped Classical BigOperators

noncomputable def innerUp (A T : Finset Plane) (s : ℝ) : Finset Pairs :=
  (blueUp A s).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T)

noncomputable def crossEdges (Y T : Finset Plane) (s : ℝ) : Finset Pairs :=
  (Y.product T).filter (fun p => dist p.1 p.2 = s)

theorem crossEdges_card (Y T : Finset Plane) (s : ℝ) :
    (crossEdges Y T s).card = ∑ q ∈ Y, (neighborsAt T s q).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => (p.1,p.2)) ?_ ?_ ?_
  · rintro ⟨q,u⟩ hh
    obtain ⟨hq,hu⟩ := Finset.mem_sigma.mp hh
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,ht⟩,hd⟩
  · rintro ⟨q,u⟩ _ ⟨r,v⟩ _ he
    cases he
    rfl
  · rintro ⟨q,u⟩ hh
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hh
    obtain ⟨hq,hu⟩ := Finset.mem_product.mp hp
    exact ⟨⟨q,u⟩, Finset.mem_sigma.mpr ⟨hq,Finset.mem_filter.mpr ⟨hu,hd⟩⟩,rfl⟩

/-- When the outside set has no blue edges, all edges are charged either to
    the existing internal budget or to incidences from outside to core. -/
theorem blueUp_le_internal_add_cross
    {A T Y : Finset Plane} (s : ℝ) (hpart : T ∪ Y = A)
    (hdisj : Disjoint T Y)
    (hno : ∀ p ∈ Y, ∀ q ∈ Y, dist p q ≠ s) :
    (blueUp A s).card ≤ (innerUp A T s).card + (crossEdges Y T s).card := by
  classical
  let f : Pairs → Pairs := fun p => if p.2 ∈ Y then p.swap else p
  suffices (blueUp A s).card ≤ (innerUp A T s ∪ crossEdges Y T s).card from
    this.trans (Finset.card_union_le _ _)
  have htY : ∀ x ∈ T, x ∉ Y := fun _ hx hy => Finset.disjoint_left.mp hdisj hx hy
  have hmem : ∀ {x}, x ∈ A → x ∈ T ∨ x ∈ Y := by
    intro x hx
    rw [← hpart] at hx
    exact Finset.mem_union.mp hx
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,y⟩ hh
    change (x,y) ∈ blueUp A s at hh
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp hh
    obtain ⟨hx,hy,hn,hd⟩ := mem_allBlue.mp hb
    change f (x,y) ∈ innerUp A T s ∪ crossEdges Y T s
    rcases hmem hx with hx' | hx' <;> rcases hmem hy with hy' | hy'
    · rw [Finset.mem_union]
      left
      simpa only [f, innerUp, ite_eq_right (htY _ hy')] using
        (Finset.mem_filter.mpr ⟨hh,hx',hy'⟩ : (x,y) ∈ innerUp A T s)
    · rw [Finset.mem_union]
      right
      simpa only [f, crossEdges, ite_eq_left hy', Prod.swap_prod_mk] using
        (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy',hx'⟩,(dist_comm y x).trans hd⟩ :
          (y,x) ∈ crossEdges Y T s)
    · rw [Finset.mem_union]
      right
      simpa only [f, crossEdges, ite_eq_right (htY _ hy')] using
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx',hy'⟩,hd⟩ :
          (x,y) ∈ crossEdges Y T s)
    · exact (hno x hx' y hy' hd).elim
  · intro p hp q hq heq
    change p ∈ blueUp A s at hp
    change q ∈ blueUp A s at hq
    have ho := (Finset.mem_filter.mp hp).2
    have ho' := (Finset.mem_filter.mp hq).2
    have hswap (h : p = q.swap) : False := by
      subst p
      change rank A q.2 < rank A q.1 at ho
      exact (not_lt_of_ge ho'.le) ho
    by_cases hp' : p.2 ∈ Y <;> by_cases hq' : q.2 ∈ Y
    · have h : p.swap = q.swap := by simpa only [f,ite_eq_left hp',ite_eq_left hq'] using heq
      simpa using congrArg Prod.swap h
    · have h : p.swap = q := by simpa only [f,ite_eq_left hp',ite_eq_right hq'] using heq
      exact (hswap (by simpa using congrArg Prod.swap h)).elim
    · exact (hswap (by simpa only [f,ite_eq_right hp',ite_eq_left hq'] using heq)).elim
    · simpa only [f,ite_eq_right hp',ite_eq_right hq'] using heq

theorem geometry_total_le_internal_add_slots
    {A T Y : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b)
    (hpart : T ∪ Y = A) (hdisj : Disjoint T Y) (hz : z ∈ Y)
    (hno : ∀ p ∈ Y, ∀ q ∈ Y, dist p q ≠ s)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ Y, ∀ u ∈ neighborsAt T s q, ∀ v ∈ neighborsAt T s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P) :
    (blueUp A s).card ≤ (innerUp A T s).card + (Y.card - 1 + P.card) := by
  have hT : T ⊆ A := by rw [← hpart]; exact Finset.subset_union_left
  have hY : Y ⊆ A := by rw [← hpart]; exact Finset.subset_union_right
  refine (blueUp_le_internal_add_cross s hpart hdisj hno).trans ?_
  rw [crossEdges_card]
  exact Nat.add_le_add_left (geometry_sum_le_card_slots G hT hY hz P hslots) _

theorem close_from_slot_budget
    {A T Y : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b)
    (hpart : T ∪ Y = A) (hdisj : Disjoint T Y) (hz : z ∈ Y)
    (hno : ∀ p ∈ Y, ∀ q ∈ Y, dist p q ≠ s)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ Y, ∀ u ∈ neighborsAt T s q, ∀ v ∈ neighborsAt T s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P)
    (hpay : (innerUp A T s).card + P.card ≤ T.card + 1) :
    (blueUp A s).card ≤ A.card := by
  have hbound := geometry_total_le_internal_add_slots G hpart hdisj hz hno P hslots
  have hcard : A.card = T.card + Y.card := by
    rw [← hpart, Finset.card_union_of_disjoint hdisj]
  have hy : 0 < Y.card := Finset.card_pos.mpr ⟨z,hz⟩
  omega

theorem close_from_slot_budget_with_triple
    {A T Y : Finset Plane} {D s t : ℝ} {z a b q0 w₁ w₂ w₃ : Plane}
    (G : Geometry A D s t z a b)
    (hpart : T ∪ Y = A) (hdisj : Disjoint T Y) (hz : z ∈ Y)
    (hno : ∀ p ∈ Y, ∀ q ∈ Y, dist p q ≠ s)
    (hq0 : q0 ∈ Y) (h₁ : w₁ ∈ neighborsAt T s q0) (h₂ : w₂ ∈ neighborsAt T s q0)
    (h₃ : w₃ ∈ neighborsAt T s q0) (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₂₃ : w₂ ≠ w₃)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ Y, ∀ u ∈ neighborsAt T s q, ∀ v ∈ neighborsAt T s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P)
    (hpay : (innerUp A T s).card + P.card ≤ T.card + 2) :
    (blueUp A s).card ≤ A.card := by
  have hT : T ⊆ A := by rw [← hpart]; exact Finset.subset_union_left
  have hY : Y ⊆ A := by rw [← hpart]; exact Finset.subset_union_right
  have hcross : (crossEdges Y T s).card ≤ Y.card - 1 + (P.card - 1) := by
    rw [crossEdges_card]
    exact geometry_sum_le_card_slots_save_one G hT hY hz hq0 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ P hslots
  have hcount := blueUp_le_internal_add_cross s hpart hdisj hno
  have hcard : A.card = T.card + Y.card := by
    rw [← hpart, Finset.card_union_of_disjoint hdisj]
  have hy : 0 < Y.card := Finset.card_pos.mpr ⟨z,hz⟩
  have hP : 0 < P.card := Finset.card_pos.mpr ⟨{w₁,w₂},hslots q0 hq0 w₁ h₁ w₂ h₂ h₁₂⟩
  omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.crossEdges_card
#print axioms BlueP132V1Assembly.blueUp_le_internal_add_cross
#print axioms BlueP132V1Assembly.geometry_total_le_internal_add_slots
#print axioms BlueP132V1Assembly.close_from_slot_budget
#print axioms BlueP132V1Assembly.close_from_slot_budget_with_triple

/- Place after BlueP132V1Assembly.Geometry and BlueP132BFrame.
   The next namespace block is verbatim from the earlier strict checked note.
   The subsequent frame adapter is an offline draft, not compiled here. -/
namespace BlueP132WideChord

private theorem cap_y_bounds (h l x y : ℝ) (hl : 0 < l) (hh : l ≤ h)
    (hx : h ≤ x) (hp : x^2+y^2 ≤ h^2+l^2) :
    -l ≤ y ∧ y ≤ l := by
  have hxx : h^2 ≤ x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+h by linarith)]
  constructor
  · by_contra! hy
    nlinarith [mul_pos (show 0 < -l-y by linarith)
      (show 0 < l-y by linarith)]
  · by_contra! hy
    nlinarith [mul_pos (show 0 < y-l by linarith)
      (show 0 < y+l by linarith)]

private theorem cap_diam_monotone (h l px py qx qy : ℝ)
    (hl : 0 < l) (hh : l ≤ h) (hqx : h ≤ qx)
    (hordx : qx ≤ px) (hordy : qy ≤ py)
    (hp : px^2+py^2 ≤ h^2+l^2) (hq : qx^2+qy^2 ≤ h^2+l^2)
    (hd : 4*l^2 ≤ (px-qx)^2+(py-qy)^2) :
    px = h ∧ py = l ∧ qx = h ∧ qy = -l := by
  have hpx : h ≤ px := le_trans hqx hordx
  have hpy := (cap_y_bounds h l px py hl hh hpx hp).2
  have hqy := (cap_y_bounds h l qx qy hl hh hqx hq).1
  have hsx : (px-qx)^2 ≤ (px-h)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqx)
      (show 0 ≤ 2*px-h-qx by linarith)]
  have hsy : (py-qy)^2 ≤ (py+l)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ qy+l by linarith)
      (show 0 ≤ 2*py+l-qy by linarith)]
  have hx : px = h := by
    by_contra hn
    have hxpos : h < px := lt_of_le_of_ne hpx (Ne.symm hn)
    nlinarith [mul_pos (show 0<h by linarith) (sub_pos.mpr hxpos),
      mul_nonneg hl.le (sub_nonneg.mpr hpy)]
  have hy : py = l := by
    by_contra hn
    have hypos : py < l := lt_of_le_of_ne hpy hn
    nlinarith [mul_pos hl (sub_pos.mpr hypos)]
  have hxq : qx = h := by linarith
  have hyq : qy = -l := by
    by_contra hn
    have hyqpos : -l < qy := lt_of_le_of_ne hqy (Ne.symm hn)
    rw [hx,hxq,hy] at hd
    rw [hy] at hordy
    nlinarith [mul_pos (show 0 < qy+l by linarith)
      (show 0 < 3*l-qy by linarith)]
  exact ⟨hx,hy,hxq,hyq⟩

theorem cap_only_shell_anchors_at_diameter (h l px py qx qy : ℝ)
    (hl : 0 < l) (hh : l ≤ h) (hpx : h ≤ px) (hqx : h ≤ qx)
    (hp : px^2+py^2 ≤ h^2+l^2) (hq : qx^2+qy^2 ≤ h^2+l^2)
    (hd : 4*l^2 ≤ (px-qx)^2+(py-qy)^2) :
    px = h ∧ qx = h ∧ ((py = l ∧ qy = -l) ∨ (py = -l ∧ qy = l)) := by
  have forward : ∀ (x y u v : ℝ), h ≤ u → u ≤ x →
      x^2+y^2 ≤ h^2+l^2 → u^2+v^2 ≤ h^2+l^2 →
      4*l^2 ≤ (x-u)^2+(y-v)^2 →
      x = h ∧ u = h ∧ ((y = l ∧ v = -l) ∨ (y = -l ∧ v = l)) := by
    intro x y u v hu hxu hx huv hhD
    rcases le_total v y with ho | ho
    · obtain ⟨hx0,hy0,hu0,hv0⟩ := cap_diam_monotone h l x y u v hl hh hu hxu ho hx huv hhD
      exact ⟨hx0,hu0,Or.inl ⟨hy0,hv0⟩⟩
    · obtain ⟨hx0,hy0,hu0,hv0⟩ := cap_diam_monotone h l x (-y) u (-v) hl hh hu hxu
        (by linarith) (by simpa only [neg_sq] using hx) (by simpa only [neg_sq] using huv)
        (by nlinarith [hhD])
      exact ⟨hx0,hu0,Or.inr ⟨by linarith,by linarith⟩⟩
  rcases le_total qx px with ho | ho
  · exact forward px py qx qy hqx ho hp hq hd
  · obtain ⟨hQ,hP,hPQ⟩ := forward qx qy px py hpx ho hq hp (by nlinarith [hd])
    rcases hPQ with h | h
    · exact ⟨hP,hQ,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨hP,hQ,Or.inl ⟨h.2,h.1⟩⟩

end BlueP132WideChord

namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (AnchorFrame lensX lensY)

private theorem lens_coords_injective {z a b : Plane} {D t : ℝ}
    (F : AnchorFrame z a b D t) {p q : Plane}
    (hx : lensX F p = lensX F q) (hy : lensY F p = lensY F q) : p = q := by
  have hs : dist p q ^ 2 = 0 := by
    simpa [BlueP132BFrame.Sq, hx, hy] using (BlueP132BFrame.lens_metric F p q).symm
  have hm : dist p q * dist p q = 0 := by simpa only [pow_two] using hs
  exact dist_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)

/-- In the closed cap on the side of ab opposite z, the only
    diameter pair is the two frozen shell anchors. -/
theorem Geometry.cap_diameter_ordered
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hp : p ∈ A) (hq : q ∈ A)
    (hpy : F.Y p ≤ 0) (hqy : F.Y q ≤ 0) (hpq : dist p q = D) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have ht : 0 ≤ t := by
    rw [← G.za]
    exact dist_nonneg
  have hD : 0 < D := lt_of_le_of_lt ht (lt_trans G.third_lt G.blue_lt)
  have hc (r : Plane) (hr : r ∈ A) :
      (lensX F r)^2 + (lensY F r)^2 ≤ F.h^2 + (D/2)^2 := by
    obtain ⟨hxz, hyz⟩ := BlueP132BFrame.lens_center_z F
    have hm := BlueP132BFrame.lens_metric F r z
    simp only [BlueP132BFrame.Sq, hxz, hyz, sub_zero] at hm
    rw [hm]
    have hs := BlueP132BFrame.sq_le_of_dist_le (G.no_escape r hr)
    nlinarith only [F.height_sq, hs]
  have hpx : F.h ≤ lensX F p := by
    unfold lensX
    linarith only [hpy]
  have hqx : F.h ≤ lensX F q := by
    unfold lensX
    linarith only [hqy]
  have hlong : 4*(D/2)^2 ≤
      (lensX F p-lensX F q)^2 + (lensY F p-lensY F q)^2 := by
    have hm := BlueP132BFrame.lens_metric F p q
    rw [hpq] at hm
    unfold BlueP132BFrame.Sq at hm
    nlinarith only [hm]
  obtain ⟨hp0,hq0,hor⟩ :=
    BlueP132WideChord.cap_only_shell_anchors_at_diameter F.h (D/2)
      (lensX F p) (lensY F p) (lensX F q) (lensY F q)
      (by linarith only [hD]) F.height_ge hpx hqx (hc p hp) (hc q hq) hlong
  obtain ⟨hax,hay⟩ := BlueP132BFrame.lens_center_a F
  obtain ⟨hbx,hby⟩ := BlueP132BFrame.lens_center_b F
  rcases hor with ⟨hp1,hq1⟩ | ⟨hp1,hq1⟩
  · exact Or.inl
      ⟨lens_coords_injective F (hp0.trans hax.symm) (hp1.trans hay.symm),
       lens_coords_injective F (hq0.trans hbx.symm) (hq1.trans hby.symm)⟩
  · exact Or.inr
      ⟨lens_coords_injective F (hp0.trans hbx.symm) (hp1.trans hby.symm),
       lens_coords_injective F (hq0.trans hax.symm) (hq1.trans hay.symm)⟩

theorem Geometry.cap_diameter_finset
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hp : p ∈ A) (hq : q ∈ A)
    (hpy : F.Y p ≤ 0) (hqy : F.Y q ≤ 0) (hpq : dist p q = D) :
    ({p,q} : Finset Plane) = {a,b} := by
  classical
  rcases G.cap_diameter_ordered F hp hq hpy hqy hpq with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
  · rw [hp',hq']
  · rw [hp',hq']
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_comm

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.cap_diameter_ordered
#print axioms BlueP132V1Assembly.Geometry.cap_diameter_finset
namespace BlueP132V1Assembly
open scoped Classical

private theorem radius_of_pair {A : Finset Plane} {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : dist p q ∈ radii A :=
  Finset.mem_image.mpr ⟨(p,q), Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,rfl⟩

theorem Geometry.non_diameter_dist_le_blue
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q)
    (hd : dist p q ≠ D) : dist p q ≤ s :=
  G.blue_max _ (radius_of_pair hp hq hne) (lt_of_le_of_ne (pair_len_le G hp hq hne) hd)

theorem Geometry.sub_blue_dist_le_third
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A) (h : dist p q < s) :
    dist p q ≤ t := by
  by_cases hne : p = q
  · subst q
    simpa using (positive_radius G.third_mem).le
  · exact G.third_max _ (radius_of_pair hp hq hne) h

/-- A red triangle supplies precisely the cycle witness used by the frozen assembler. -/
theorem oddRedCycle_of_triangle {A : Finset Plane} {D : ℝ} {p q r : Plane}
    (hD : 0 < D) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (h₁ : dist p q = D) (h₂ : dist q r = D) (h₃ : dist r p = D) :
    HasOddRedCycle A D := by
  have nod (x y : Plane) (h : dist x y = D) : x ≠ y := by
    intro he
    subst y
    exact (ne_of_gt hD) (by simpa using h.symm)
  have hneq₁ := nod p q h₁
  have hneq₂ := nod q r h₂
  have hneq₃ := nod r p h₃
  refine ⟨3, by decide, ⟨1, rfl⟩, ![p,q,r], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hneq₁, Ne.symm hneq₂, Ne.symm hneq₃]
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> norm_num [fnext] <;> assumption

noncomputable def redFan (A : Finset Plane) (D : ℝ) (a b : Plane) : Finset Plane :=
  A.filter (fun p => p ≠ b ∧ dist a p = D)

theorem Geometry.red_fans_disjoint_of_no_odd
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D) :
    Disjoint (redFan A D a b) (redFan A D b a) := by
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨hp,_,hap⟩ := Finset.mem_filter.mp hpa
  obtain ⟨_,_,hbp⟩ := Finset.mem_filter.mp hpb
  exact hodd (oddRedCycle_of_triangle (positive_radius G.diam_mem) G.a_mem G.b_mem hp
    G.ab hbp ((dist_comm p a).trans hap))

theorem Geometry.red_fan_same_non_red
    {A : Finset Plane} {D s t : ℝ} {z a b c d u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D) (hc : c ∈ A)
    (hu : u ∈ redFan A D c d) (hv : v ∈ redFan A D c d) :
    dist u v ≠ D := by
  intro huv
  obtain ⟨hu,_,hcu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,_,hcv⟩ := Finset.mem_filter.mp hv
  exact hodd (oddRedCycle_of_triangle (positive_radius G.diam_mem) hc hu hv
    hcu huv ((dist_comm v c).trans hcv))

theorem Geometry.red_fan_cross_non_red
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane}
    (G : Geometry A D s t z a b)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D b a) :
    dist u v ≠ D := by
  intro huv
  obtain ⟨hu,hub,hau⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,hva,hbv⟩ := Finset.mem_filter.mp hv
  have hD := positive_radius G.diam_mem
  exact BlueP132BFrame.no_blue_C4 a u v b D D (Ne.symm hva) hub hau huv
    ((dist_comm v b).trans hbv) ((dist_comm b a).trans G.ab)
    (pair_len_le G G.a_mem hv (Ne.symm hva)) (pair_len_le G hu G.b_mem hub)
    (by nlinarith only [sq_pos_of_pos hD])

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.oddRedCycle_of_triangle
#print axioms BlueP132V1Assembly.Geometry.red_fans_disjoint_of_no_odd
#print axioms BlueP132V1Assembly.Geometry.red_fan_same_non_red
#print axioms BlueP132V1Assembly.Geometry.red_fan_cross_non_red
/- P132 B half-lens and proper crossing handoff. Offline draft, new glue
   not compiled here. Hoist Mathlib.Tactic.FinCases to top-level imports.
   The first namespace subsection below is verbatim old strict source,
   including genuine short threshold s < D and Euclidean determinant signs. -/
namespace BlueP132UniqueD

theorem sq_mono (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
  have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith only [hx,hxy])
  nlinarith only [hh]

private theorem sq_mono_strict (x y : ℝ) (hx : 0≤x) (hxy : x<y) : x^2<y^2 := by
  have hh := mul_pos (sub_pos.mpr hxy) (show 0<y+x by linarith only [hx,hxy])
  nlinarith only [hh]

private theorem lens_half_shorter_ordered (D s px py qx qy : ℝ)
    (hpx0 : (px+D/2)^2+py^2≤s^2) (hpx1 : (px-D/2)^2+py^2≤s^2)
    (hqx : |qx|<D/2)
    (hPos : 0≤py ∧ 0≤qy ∨ py≤0 ∧ qy≤0) (hOrder : |qy|≤|py|) :
    (px-qx)^2+(py-qy)^2<s^2 := by
  have hPx : (|px|+D/2)^2+py^2≤s^2 := by
    by_cases hh : 0≤px
    · simpa only [abs_of_nonneg hh] using hpx0
    · rw [abs_of_neg (lt_of_not_ge hh)]
      nlinarith only [hpx1]
  have hAbs : |px-qx|≤|px|+|qx| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le px (-qx)
  have hdx : |px-qx| < (|px|+D/2) := hAbs.trans_lt (by linarith only [hqx])
  have hdy : |py-qy|≤|py| := by
    rcases hPos with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [abs_of_nonneg hq,abs_of_nonneg hp] at hOrder
      rw [abs_of_nonneg (sub_nonneg.mpr hOrder),abs_of_nonneg hp]
      linarith only [hq]
    · rw [abs_of_nonpos hq,abs_of_nonpos hp] at hOrder
      rw [abs_of_nonpos (sub_nonpos.mpr (by linarith only [hOrder])),abs_of_nonpos hp]
      linarith only [hq]
  have h1 := sq_mono_strict _ _ (abs_nonneg (px-qx)) hdx
  have h2 := sq_mono _ _ (abs_nonneg (py-qy)) hdy
  rw [sq_abs] at h1
  rw [sq_abs,sq_abs] at h2
  linarith only [hPx,h1,h2]

private theorem lens_horizontal_bound_strict (D s x y : ℝ)
    (hs : 0<s) (hSD : s<D)
    (hl : (x+D/2)^2+y^2≤s^2) (hr : (x-D/2)^2+y^2≤s^2) :
    |x|<D/2 := by
  have hh : (|x|+D/2)^2≤s^2 := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
      linarith only [hl,sq_nonneg y]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      nlinarith only [hr,sq_nonneg y]
  by_contra hn
  have hX' : s < (|x|+D/2) := by linarith only [hSD,le_of_not_gt hn]
  exact (not_lt_of_ge hh) (sq_mono_strict _ _ hs.le hX')

theorem same_half_lens_strict (D s px py qx qy : ℝ)
    (hs : 0<s) (hSD : s<D)
    (hpx0 : (px+D/2)^2+py^2≤s^2) (hpx1 : (px-D/2)^2+py^2≤s^2)
    (hqx0 : (qx+D/2)^2+qy^2≤s^2) (hqx1 : (qx-D/2)^2+qy^2≤s^2)
    (hPos : 0≤py ∧ 0≤qy ∨ py≤0 ∧ qy≤0) :
    (px-qx)^2+(py-qy)^2<s^2 := by
  by_cases hOrd : |qy|≤|py|
  · exact lens_half_shorter_ordered D s px py qx qy hpx0 hpx1
      (lens_horizontal_bound_strict D s qx qy hs hSD hqx0 hqx1) hPos hOrd
  · have hs1 : (qx-px)^2+(qy-py)^2<s^2 :=
      lens_half_shorter_ordered D s qx qy px py hqx0 hqx1
        (lens_horizontal_bound_strict D s px py hs hSD hpx0 hpx1)
        (hPos.imp And.symm And.symm) (le_of_not_ge hOrd)
    have he : (px-qx)^2+(py-qy)^2=(qx-px)^2+(qy-py)^2 := by ring
    exact he.trans_lt hs1

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def side (a b p : Plane) : ℝ := (b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)

private def longitudinal (a b p : Plane) : ℝ := (b 0-a 0)*(p 0-a 0)+(b 1-a 1)*(p 1-a 1)

private theorem coord_dist_sq (p q : Plane) :
    (p 0-q 0)^2+(p 1-q 1)^2=dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem long_pair_crosses_anchor_diameter (a b p q : Plane) (s D : ℝ)
    (hs : 0<s) (hSD : s<D) (hab : dist a b=D)
    (hpa : dist p a≤s) (hpb : dist p b≤s) (hqa : dist q a≤s) (hqb : dist q b≤s)
    (hpq : s≤dist p q) : (0<side a b p ∧ side a b q<0) ∨
      (side a b p<0 ∧ 0<side a b q) := by
  have hDto : 0<D := hs.trans hSD
  let X (r : Plane) := longitudinal a b r-D^2/2
  let Y (r : Plane) := side a b r
  have hAB : (b 0-a 0)^2+(b 1-a 1)^2=D^2 := by
    rw [coord_dist_sq,dist_comm,hab]
  have hd (u v : Plane) : (X u-X v)^2+(Y u-Y v)^2=D^2*dist u v ^ 2 := by
    rw [←coord_dist_sq]
    dsimp only [X,Y,longitudinal,side]
    linear_combination ((u 0-v 0)^2+(u 1-v 1)^2)*hAB
  have hXa : X a= -D^2/2 := by
    simp only [X,longitudinal,sub_self,mul_zero,zero_add]
    ring
  have hXb : X b= D^2/2 := by
    dsimp only [X,longitudinal]
    linear_combination hAB
  have hYa : Y a=0 := by simp [Y,side]
  have hYb : Y b=0 := by dsimp [Y,side]; ring
  have h1 (u : Plane) (hu : dist u a≤s) : (X u + D^2/2)^2+(Y u)^2≤(D*s)^2 := by
    have he := hd u a
    rw [hXa,hYa] at he
    have hm := mul_le_mul_of_nonneg_left (sq_mono _ _ dist_nonneg hu) (sq_nonneg D)
    nlinarith only [he,hm]
  have h2 (u : Plane) (hu : dist u b≤s) : (X u - D^2/2)^2+(Y u)^2≤(D*s)^2 := by
    have he := hd u b
    rw [hXb,hYb] at he
    have hm := mul_le_mul_of_nonneg_left (sq_mono _ _ dist_nonneg hu) (sq_nonneg D)
    nlinarith only [he,hm]
  change (0<Y p ∧ Y q<0) ∨ (Y p<0 ∧ 0<Y q)
  have hOpp (hSame : (0≤Y p ∧ 0≤Y q) ∨ (Y p≤0 ∧ Y q≤0)) : False := by
    have hh := same_half_lens_strict (D^2) (D*s) (X p) (Y p) (X q) (Y q)
      (mul_pos hDto hs) (by nlinarith only [mul_pos hDto (sub_pos.mpr hSD)])
      (h1 p hpa) (h2 p hpb) (h1 q hqa) (h2 q hqb) hSame
    rw [hd] at hh
    have hm := mul_le_mul_of_nonneg_left (sq_mono _ _ hs.le hpq) (sq_nonneg D)
    nlinarith only [hh,hm]
  by_cases hp : 0<Y p
  · have hq : Y q<0 := by
      by_contra hn
      exact hOpp (Or.inl ⟨hp.le,le_of_not_gt hn⟩)
    exact Or.inl ⟨hp,hq⟩
  · have hp' : Y p≤0 := le_of_not_gt hp
    have hq : 0<Y q := by
      by_contra hn
      exact hOpp (Or.inr ⟨hp',le_of_not_gt hn⟩)
    have hp'' : Y p<0 := by
      by_contra hn
      exact hOpp (Or.inl ⟨le_of_not_gt hn,hq.le⟩)
    exact Or.inr ⟨hp'',hq⟩

private theorem interpolate_opposite (P Q : ℝ)
    (hs : (0 < P ∧ Q < 0) ∨ (P < 0 ∧ 0 < Q)) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (1-u)*P+u*Q=0 := by
  rcases hs with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have hden : 0 < P-Q := by linarith only [hp,hq]
    refine ⟨P/(P-Q),div_pos hp hden,(div_lt_iff₀ hden).2 (by linarith only [hq]),?_⟩
    field_simp [ne_of_gt hden] <;> ring
  · have hden : 0 < Q-P := by linarith only [hp,hq]
    refine ⟨(-P)/(Q-P),div_pos (by linarith only [hp]) hden,
      (div_lt_iff₀ hden).2 (by linarith only [hq]),?_⟩
    field_simp [ne_of_gt hden] <;> ring

/-- For arbitrary real planar anchors a,b, the old strict signs
    imply an intersection with both affine coefficients strictly interior.
    This theorem checks the actual affine-point equality, not just a line. -/
theorem short_half_lens_properly_crosses
    (a b p q : Plane) (s D : ℝ)
    (hs : 0<s) (hSD : s<D) (hab : dist a b=D)
    (hpa : dist p a≤s) (hpb : dist p b≤s) (hqa : dist q a≤s) (hqb : dist q b≤s)
    (hpq : s≤dist p q) :
    ∃ u v : ℝ, 0<u ∧ u<1 ∧ 0<v ∧ v<1 ∧
      (1-u) • p + u • q = (1-v) • a + v • b := by
  have hD : 0<D := hs.trans hSD
  have hD2 : 0<D^2 := pow_pos hD 2
  have hsD2 := sq_mono_strict s D hs.le hSD
  obtain ⟨u,hu0,hu1,hY⟩ := interpolate_opposite _ _
    (long_pair_crosses_anchor_diameter a b p q s D hs hSD hab hpa hpb hqa hqb hpq)
  have projection_box (r : Plane) (hra : dist r a≤s) (hrb : dist r b≤s) :
      0 < longitudinal a b r ∧ longitudinal a b r < D^2 := by
    have hdot : 2*longitudinal a b r = D^2 + dist r a ^ 2 - dist r b ^ 2 := by
      calc
        _ = ((b 0-a 0)^2+(b 1-a 1)^2) + ((r 0-a 0)^2+(r 1-a 1)^2)
            - ((r 0-b 0)^2+(r 1-b 1)^2) := by
              unfold longitudinal
              ring
        _ = _ := by rw [coord_dist_sq b a,coord_dist_sq r a,coord_dist_sq r b,dist_comm b a,hab]
    have hA := sq_mono _ _ dist_nonneg hra
    have hB := sq_mono _ _ dist_nonneg hrb
    exact ⟨by nlinarith only [hdot,hB,hsD2,sq_nonneg (dist r a)],
      by nlinarith only [hdot,hA,hsD2,sq_nonneg (dist r b)]⟩
  obtain ⟨hTp0,hTp1⟩ := projection_box p hpa hpb
  obtain ⟨hTq0,hTq1⟩ := projection_box q hqa hqb
  let M := (1-u)*longitudinal a b p+u*longitudinal a b q
  have hu' : 0<1-u := sub_pos.mpr hu1
  have hM0 : 0<M := add_pos (mul_pos hu' hTp0) (mul_pos hu0 hTq0)
  have hM1 : M<D^2 := by
    have hPos := add_pos (mul_pos hu' (sub_pos.mpr hTp1)) (mul_pos hu0 (sub_pos.mpr hTq1))
    dsimp only [M]
    nlinarith only [hPos]
  let v := M/D^2
  have hvM : v*D^2 = M := by
    dsimp only [v]
    field_simp [ne_of_gt hD2] <;> ring
  refine ⟨u,v,hu0,hu1,div_pos hM0 hD2,
    (div_lt_iff₀ hD2).2 (by simpa only [one_mul] using hM1),?_⟩
  let dx : ℝ := b 0-a 0
  let dy : ℝ := b 1-a 1
  let rx : ℝ := ((1-u)*p 0+u*q 0)-((1-v)*a 0+v*b 0)
  let ry : ℝ := ((1-u)*p 1+u*q 1)-((1-v)*a 1+v*b 1)
  have hAB : dx^2+dy^2 = D^2 := by
    change (b 0-a 0)^2+(b 1-a 1)^2=D^2
    rw [coord_dist_sq,dist_comm b a,hab]
  have hdot : dx*rx+dy*ry=0 := by
    dsimp only [M, longitudinal] at hvM
    dsimp only [dx, dy] at hAB
    dsimp only [dx,dy,rx,ry]
    linear_combination -hvM-v*hAB
  have hdet : dx*ry-dy*rx=0 := by
    unfold side at hY
    dsimp only [dx,dy,rx,ry]
    linear_combination hY
  have hxr : D^2*rx=0 := by linear_combination dx*hdot-dy*hdet-rx*hAB
  have hyr : D^2*ry=0 := by linear_combination dy*hdot+dx*hdet-ry*hAB
  have hxr0 : rx=0 := (mul_eq_zero.mp hxr).resolve_left (ne_of_gt hD2)
  have hyr0 : ry=0 := (mul_eq_zero.mp hyr).resolve_left (ne_of_gt hD2)
  ext i
  fin_cases i
  · change (1-u)*p 0+u*q 0 = (1-v)*a 0+v*b 0
    exact sub_eq_zero.mp hxr0
  · change (1-u)*p 1+u*q 1 = (1-v)*a 1+v*b 1
    exact sub_eq_zero.mp hyr0

end BlueP132UniqueD

namespace BlueP132BFrame

/-- The exact same old half-lens sign lemma in the already assembled
    shell frame: no reliance on how its vertical reflection was chosen. -/
theorem AnchorFrame.short_half_lens_opposite
    {z a b p q : Plane} {D t s : ℝ} (F : AnchorFrame z a b D t)
    (hs : 0<s) (hSD : s<D)
    (hpa : dist p a≤s) (hpb : dist p b≤s) (hqa : dist q a≤s) (hqb : dist q b≤s)
    (hpq : s≤dist p q) :
    (0<F.Y p ∧ F.Y q<0) ∨ (F.Y p<0 ∧ 0<F.Y q) := by
  have hleft (r : Plane) (hr : dist r a≤s) : (F.X r - D/2 + D/2)^2+(F.Y r)^2≤s^2 := by
    have hm := F.metric r a
    simp only [Sq,F.Xa,F.Ya,sub_zero] at hm
    nlinarith only [hm,sq_le_of_dist_le hr]
  have hright (r : Plane) (hr : dist r b≤s) : (F.X r - D/2 - D/2)^2+(F.Y r)^2≤s^2 := by
    have hm := F.metric r b
    simp only [Sq,F.Xb,F.Yb,sub_zero] at hm
    nlinarith only [hm,sq_le_of_dist_le hr]
  have H (hc : (0≤F.Y p ∧ 0≤F.Y q) ∨ (F.Y p≤0 ∧ F.Y q≤0)) : False := by
    have ht := BlueP132UniqueD.same_half_lens_strict D s
      (F.X p-D/2) (F.Y p) (F.X q-D/2) (F.Y q) hs hSD
      (hleft p hpa) (hright p hpb) (hleft q hqa) (hright q hqb) hc
    have he := F.metric p q
    unfold Sq at he
    have hh : s^2≤dist p q ^ 2 := by
      have hm : 0≤(dist p q-s)*(dist p q+s) :=
        mul_nonneg (sub_nonneg.mpr hpq) (by linarith only [hs,hpq])
      nlinarith only [hm]
    nlinarith only [ht,he,hh]
  by_cases hp : 0<F.Y p
  · exact Or.inl ⟨hp,lt_of_not_ge (fun hn => H (Or.inl ⟨hp.le,hn⟩))⟩
  · have hqn : ¬ F.Y q≤0 := fun hn => H (Or.inr ⟨le_of_not_gt hp,hn⟩)
    have hq0 : 0<F.Y q := lt_of_not_ge hqn
    exact Or.inr ⟨lt_of_not_ge (fun hn => H (Or.inl ⟨hn,hq0.le⟩)),hq0⟩

end BlueP132BFrame

#print axioms BlueP132UniqueD.short_half_lens_properly_crosses
#print axioms BlueP132BFrame.AnchorFrame.short_half_lens_opposite
namespace BlueP132BFrame

theorem same_fan_pair_sq_lt_anchor
    {D X Y U V : ℝ} (hD : 0 < D) (hX : 0 < X) (hU : 0 < U)
    (hY : 0 < Y) (hV : 0 < V) (hord : X ≤ U)
    (hA : X^2+Y^2 = D^2) (hB : U^2+V^2 = D^2) :
    Sq X Y U V < Sq X Y D 0 := by
  have hUV : U < D := by
    by_contra! hu
    have hm := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hU,hD] : 0 ≤ U+D)
    nlinarith only [hm,hB,sq_pos_of_pos hV]
  have hVY : V ≤ Y := by
    by_contra! hv
    have hm := mul_pos (sub_pos.mpr hv) (by linarith only [hV,hY] : 0 < V+Y)
    have hx := mul_nonneg (sub_nonneg.mpr hord) (by linarith only [hU,hX] : 0 ≤ U+X)
    nlinarith only [hm,hx,hA,hB]
  have hXD : X ≤ D := hord.trans hUV.le
  have hm₁ := mul_nonneg (sub_nonneg.mpr hVY) hV.le
  have hm₂ := mul_nonneg (sub_nonneg.mpr hXD) (sub_nonneg.mpr hUV.le)
  have hm₃ := mul_pos hU (sub_pos.mpr hUV)
  unfold Sq
  nlinarith only [hm₁,hm₂,hm₃,hA,hB]

end BlueP132BFrame

namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.redFan_left_coords
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hp : p ∈ redFan A D a b) (hpb : dist p b ≤ s) :
    0 < F.X p ∧ 0 < F.Y p ∧ (F.X p)^2+(F.Y p)^2 = D^2 := by
  obtain ⟨hp,hne,hap⟩ := Finset.mem_filter.mp hp
  have hD := positive_radius G.diam_mem
  have hY : 0 < F.Y p := by
    by_contra! hy
    have hya : F.Y a ≤ 0 := by rw [F.Ya]
    rcases G.cap_diameter_ordered F G.a_mem hp hya hy hap with h | h
    · exact hne h.2
    · exact (ne_of_gt hD) (by rw [← G.ab,h.1,dist_self])
  have ha : (F.X p)^2+(F.Y p)^2 = D^2 := by
    simpa [BlueP132BFrame.Sq,F.Xa,F.Ya,dist_comm p a,hap] using F.metric p a
  have hb : (F.X p-D)^2+(F.Y p)^2 ≤ s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xb,F.Yb] using
      (F.metric p b).trans_le (BlueP132BFrame.sq_le_of_dist_le hpb)
  have hs := positive_radius G.blue_mem
  have hm := mul_pos (sub_pos.mpr G.blue_lt) (by linarith only [hD,hs] : 0 < D+s)
  have hX : 0 < F.X p := by
    by_contra! hx
    have hd := mul_nonneg hD.le (neg_nonneg.mpr hx)
    nlinarith only [ha,hb,hm,hd,sq_pos_of_pos hD]
  exact ⟨hX,hY,ha⟩

theorem Geometry.redFan_left_pair_short
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane} (G : Geometry A D s t z a b)
    (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D a b)
    (hub : dist u b ≤ s) (hvb : dist v b ≤ s) :
    dist u v < s := by
  obtain ⟨hXu,hYu,hu'⟩ := G.redFan_left_coords F hu hub
  obtain ⟨hXv,hYv,hv'⟩ := G.redFan_left_coords F hv hvb
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have gone (p q : Plane) (hp : dist p b ≤ s)
      (h : BlueP132BFrame.Sq (F.X p) (F.Y p) (F.X q) (F.Y q) <
        BlueP132BFrame.Sq (F.X p) (F.Y p) D 0) : dist p q < s := by
    have he : BlueP132BFrame.Sq (F.X p) (F.Y p) D 0 = dist p b ^ 2 := by
      simpa only [F.Xb,F.Yb] using F.metric p b
    rw [F.metric p q,he] at h
    by_contra! hb
    have h₁ := BlueP132BFrame.sq_le_of_dist_le hp
    have h₂ := mul_nonneg (sub_nonneg.mpr hb)
      (by linarith only [hb,hs] : 0 ≤ dist p q+s)
    nlinarith only [h,h₁,h₂]
  rcases le_total (F.X u) (F.X v) with h | h
  · exact gone u v hub
      (BlueP132BFrame.same_fan_pair_sq_lt_anchor hD hXu hXv hYu hYv h hu' hv')
  · rw [dist_comm]
    exact gone v u hvb
      (BlueP132BFrame.same_fan_pair_sq_lt_anchor hD hXv hXu hYv hYu h hv' hu')

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.redFan_left_coords
#print axioms BlueP132V1Assembly.Geometry.redFan_left_pair_short
namespace BlueP132V1Assembly

theorem Geometry.common_blue_anchor_unique
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a = s) (hpb : dist p b = s)
    (hqa : dist q a = s) (hqb : dist q b = s) : p = q := by
  by_contra hpq
  have hD := positive_radius G.diam_mem
  have hn : a ≠ b := by
    intro h
    have hh := G.ab
    rw [h,dist_self] at hh
    exact (ne_of_gt hD) hh.symm
  have ht := positive_radius G.third_mem
  have hm := mul_pos (sub_pos.mpr G.third_lt) (by linarith only [G.third_lt,ht] : 0 < s+t)
  have hgap : D^2 < 2*s^2 := by nlinarith only [hm,G.wide]
  exact BlueP132BFrame.no_blue_C4 a p b q s D hn hpq
    ((dist_comm a p).trans hpa) hpb ((dist_comm b q).trans hqb) hqa
    G.ab.le (pair_len_le G hp hq hpq) hgap

theorem Geometry.common_blue_anchor_coords
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hp : p ∈ A) (hpa : dist p a = s) (hpb : dist p b = s) :
    F.X p = D/2 ∧ (F.Y p)^2 = s^2-D^2/4 ∧ F.h < F.Y p := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hts := G.third_lt
  have htD := hts.trans G.blue_lt
  have hh : 0 < F.h := (by linarith only [hD] : 0 < D/2).trans_le F.height_ge
  have ha : (F.X p)^2+(F.Y p)^2 = s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xa,F.Ya,hpa] using F.metric p a
  have hb : (F.X p-D)^2+(F.Y p)^2 = s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xb,F.Yb,hpb] using F.metric p b
  have hm : D*(2*F.X p-D)=0 := by nlinarith only [ha,hb]
  have hX : F.X p = D/2 := by
    rcases mul_eq_zero.mp hm with hd | hx
    · exact (ne_of_gt hD hd).elim
    · linarith only [hx]
  have hYsq : (F.Y p)^2=s^2-D^2/4 := by rw [hX] at ha; nlinarith only [ha]
  have hst := mul_pos (sub_pos.mpr hts) (by linarith only [ht,hts] : 0 < s+t)
  have hYY : (F.h)^2 < (F.Y p)^2 := by nlinarith only [hYsq,F.height_sq,hst]
  have hpz : (F.Y p-F.h)^2 ≤ t^2 := by
    simpa [BlueP132BFrame.Sq,F.Xz,F.Yz,hX] using
      (F.metric p z).trans_le (BlueP132BFrame.sq_le_of_dist_le (G.no_escape p hp))
  have hy : F.h < F.Y p := by
    by_contra! hle
    have hneg : F.Y p < -F.h := by
      by_contra! hh'
      have hprod := mul_nonneg (sub_nonneg.mpr hle) (by linarith only [hh'] : 0 ≤ F.h+F.Y p)
      nlinarith only [hprod,hYY]
    have hL : t < F.h-F.Y p := by linarith only [F.height_ge,hneg,htD]
    have hprod := mul_pos (sub_pos.mpr hL) (by linarith only [ht,hL] : 0 < F.h-F.Y p+t)
    nlinarith only [hprod,hpz]
  exact ⟨hX,hYsq,hy⟩

theorem Geometry.blue_to_common_anchor_in_cap
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hp : p ∈ A) (hpa : dist p a = s) (hpb : dist p b = s)
    (hqa : dist q a ≤ s) (hqb : dist q b ≤ s) (hpq : dist p q = s) :
    F.Y q < 0 := by
  have hY := (G.common_blue_anchor_coords F hp hpa hpb).2.2
  have hh : 0 < F.h := (by linarith only [positive_radius G.diam_mem] : 0 < D/2).trans_le F.height_ge
  have hsign := F.short_half_lens_opposite
    (positive_radius G.blue_mem) G.blue_lt hpa.le hpb.le hqa hqb hpq.ge
  rcases hsign with hs | hs
  · exact hs.2
  · exact ((not_lt_of_ge (hh.trans hY).le) hs.1).elim

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.common_blue_anchor_unique
#print axioms BlueP132V1Assembly.Geometry.common_blue_anchor_coords
#print axioms BlueP132V1Assembly.Geometry.blue_to_common_anchor_in_cap
/- Append after the short-threshold package, same Lean source file so
   its private original kernels are available. Use Mathlib.Tactic.FinCases.
   The two scalar declarations below are copied verbatim from strict Lean.
   Present Euclidean and crossing glue is an offline draft. -/
namespace BlueP132UniqueD

private theorem lens_horizontal_strict_excluding_anchors (D x y : ℝ)
    (hD : 0<D)
    (ha : (x+D/2)^2+y^2≤D^2) (hb : (x-D/2)^2+y^2≤D^2)
    (hna : ¬(x= -D/2 ∧ y=0)) (hnb : ¬(x=D/2 ∧ y=0)) :
    |x|<D/2 := by
  have ht : (|x|+D/2)^2+y^2≤D^2 := by
    by_cases hx : 0≤x
    · rwa [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      nlinarith only [hb]
  by_contra hn
  have hx : D/2≤|x| := le_of_not_gt hn
  have hx' : |x|≤D/2 := by
    by_contra hh
    have hp : D<(|x|+D/2) := by linarith only [lt_of_not_ge hh]
    have hsq := sq_mono_strict _ _ hD.le hp
    linarith only [hsq,sq_nonneg y,ht]
  have he := le_antisymm hx' hx
  rw [he] at ht
  have hy : y=0 := by
    by_contra hh
    have hpy := sq_pos_of_ne_zero hh
    nlinarith only [ht,hpy]
  by_cases hh : 0≤x
  · rw [abs_of_nonneg hh] at he
    exact hnb ⟨he,hy⟩
  · rw [abs_of_neg (lt_of_not_ge hh)] at he
    exact hna ⟨by linarith only [he],hy⟩

theorem same_half_diameter_lens_strict_excluding_anchors (D px py qx qy : ℝ)
    (hD : 0<D)
    (hpx0 : (px+D/2)^2+py^2≤D^2) (hpx1 : (px-D/2)^2+py^2≤D^2)
    (hqx0 : (qx+D/2)^2+qy^2≤D^2) (hqx1 : (qx-D/2)^2+qy^2≤D^2)
    (hnpa : ¬(px= -D/2 ∧ py=0)) (hnpb : ¬(px=D/2 ∧ py=0))
    (hnqa : ¬(qx= -D/2 ∧ qy=0)) (hnqb : ¬(qx=D/2 ∧ qy=0))
    (hPos : 0≤py ∧ 0≤qy ∨ py≤0 ∧ qy≤0) :
    (px-qx)^2+(py-qy)^2<D^2 := by
  by_cases hOrd : |qy|≤|py|
  · exact lens_half_shorter_ordered D D px py qx qy hpx0 hpx1
      (lens_horizontal_strict_excluding_anchors D qx qy hD hqx0 hqx1 hnqa hnqb) hPos hOrd
  · have hs1 : (qx-px)^2+(qy-py)^2<D^2 :=
      lens_half_shorter_ordered D D qx qy px py hqx0 hqx1
        (lens_horizontal_strict_excluding_anchors D px py hD hpx0 hpx1 hnpa hnpb)
        (hPos.imp And.symm And.symm) (le_of_not_ge hOrd)
    have he : (px-qx)^2+(py-qy)^2=(qx-px)^2+(qy-py)^2 := by ring
    exact he.trans_lt hs1

/-- Proper diameter sides. Distinctness of p,q follows already from
    dist p q = D and a != b, so there are only five explicit exclusions. -/
theorem diam_pair_strict_sides (a b p q : Plane) (D : ℝ)
    (hab_ne : a ≠ b) (hpa_ne : p ≠ a) (hpb_ne : p ≠ b)
    (hqa_ne : q ≠ a) (hqb_ne : q ≠ b)
    (hab : dist a b = D) (hpq : dist p q = D)
    (hpa : dist p a ≤ D) (hpb : dist p b ≤ D)
    (hqa : dist q a ≤ D) (hqb : dist q b ≤ D) :
    (0<side a b p ∧ side a b q<0) ∨ (side a b p<0 ∧ 0<side a b q) := by
  have hD : 0 < D := by rw [←hab]; exact dist_pos.mpr hab_ne
  have hD2 : 0 < D^2 := pow_pos hD 2
  let X (r : Plane) := longitudinal a b r-D^2/2
  let Y (r : Plane) := side a b r
  have hAB : (b 0-a 0)^2+(b 1-a 1)^2=D^2 := by
    rw [coord_dist_sq b a,dist_comm b a,hab]
  have hd (u v : Plane) : (X u-X v)^2+(Y u-Y v)^2=D^2*dist u v ^ 2 := by
    rw [←coord_dist_sq]
    dsimp only [X,Y,longitudinal,side]
    linear_combination ((u 0-v 0)^2+(u 1-v 1)^2)*hAB
  have hXa : X a= -D^2/2 := by
    simp only [X,longitudinal,sub_self,mul_zero,zero_add]
    ring
  have hXb : X b= D^2/2 := by
    dsimp only [X,longitudinal]
    linear_combination hAB
  have hYa : Y a=0 := by simp [Y,side]
  have hYb : Y b=0 := by dsimp [Y,side]; ring
  have h1 (u : Plane) (hu : dist u a≤D) :
      (X u + D^2/2)^2+(Y u)^2≤(D^2)^2 := by
    have he := hd u a
    rw [hXa,hYa] at he
    have hm := mul_le_mul_of_nonneg_left (sq_mono _ _ dist_nonneg hu) (sq_nonneg D)
    nlinarith only [he,hm]
  have h2 (u : Plane) (hu : dist u b≤D) :
      (X u - D^2/2)^2+(Y u)^2≤(D^2)^2 := by
    have he := hd u b
    rw [hXb,hYb] at he
    have hm := mul_le_mul_of_nonneg_left (sq_mono _ _ dist_nonneg hu) (sq_nonneg D)
    nlinarith only [he,hm]
  have extXY (u v : Plane) (hx : X u = X v) (hy : Y u = Y v) : u = v := by
    have hmul : D^2 * dist u v ^ 2 = 0 := by
      simpa [hx,hy] using (hd u v).symm
    have hs : dist u v ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hD2)
    have hh : dist u v * dist u v = 0 := by simpa only [pow_two] using hs
    exact dist_eq_zero.mp ((mul_eq_zero.mp hh).elim id id)
  have hn1 (u : Plane) (hn : u≠a) : ¬(X u= -D^2/2 ∧ Y u=0) := by
    rintro ⟨hx,hy⟩
    exact hn (extXY u a (hx.trans hXa.symm) (hy.trans hYa.symm))
  have hn2 (u : Plane) (hn : u≠b) : ¬(X u=D^2/2 ∧ Y u=0) := by
    rintro ⟨hx,hy⟩
    exact hn (extXY u b (hx.trans hXb.symm) (hy.trans hYb.symm))
  change (0<Y p ∧ Y q<0) ∨ (Y p<0 ∧ 0<Y q)
  have bad (hh : (0≤Y p ∧ 0≤Y q) ∨ (Y p≤0 ∧ Y q≤0)) : False := by
    have h := same_half_diameter_lens_strict_excluding_anchors (D^2)
      (X p) (Y p) (X q) (Y q) hD2 (h1 p hpa) (h2 p hpb) (h1 q hqa) (h2 q hqb)
      (hn1 p hpa_ne) (hn2 p hpb_ne) (hn1 q hqa_ne) (hn2 q hqb_ne) hh
    rw [hd, hpq] at h
    nlinarith only [h]
  by_cases hp : 0<Y p
  · exact Or.inl ⟨hp,lt_of_not_ge (fun hq => bad (Or.inl ⟨hp.le,hq⟩))⟩
  · have hq : 0<Y q := lt_of_not_ge (fun hq => bad (Or.inr ⟨le_of_not_gt hp,hq⟩))
    exact Or.inr ⟨lt_of_not_ge (fun hh => bad (Or.inl ⟨hh,hq.le⟩)),hq⟩

theorem side_cycle (a b c : Plane) : side a b c = side b c a := by unfold side; ring
theorem side_reverse (a b c : Plane) : side b a c = -(side a b c) := by unfold side; ring
theorem side_self_left (a b : Plane) : side a b a = 0 := by simp [side]
theorem side_self_right (a b : Plane) : side a b b = 0 := by unfold side; ring

def Opposite (a b p q : Plane) : Prop :=
  (0<side a b p ∧ side a b q<0) ∨ (side a b p<0 ∧ 0<side a b q)

def OpenCross (a b p q : Plane) : Prop :=
  ∃ u v : ℝ, 0<u ∧ u<1 ∧ 0<v ∧ v<1 ∧
    (1-u) • p + u • q = (1-v) • a + v • b

theorem side_interpolate (a b p q : Plane) (u : ℝ) :
    side a b ((1-u) • p + u • q) = (1-u)*side a b p+u*side a b q := by
  unfold side
  change (b 0-a 0)*(((1-u)*p 1+u*q 1)-a 1)
      -(b 1-a 1)*(((1-u)*p 0+u*q 0)-a 0) = _
  ring

private theorem endpoints_difference (a b p q : Plane) :
    side a b q-side a b p = -(side p q b-side p q a) := by unfold side; ring

private theorem opposite_from_affine_zero (P Q u : ℝ) (hu0 : 0<u) (hu1 : u<1)
    (hne : P≠0) (hzero : (1-u)*P+u*Q=0) :
    (0<P ∧ Q<0) ∨ (P<0 ∧ 0<Q) := by
  have hu' : 0<1-u := sub_pos.mpr hu1
  rcases lt_or_gt_of_ne hne with hp | hp
  · refine Or.inr ⟨hp,lt_of_not_ge ?_⟩
    intro hq
    nlinarith only [hzero,mul_neg_of_pos_of_neg hu' hp,mul_nonpos_of_nonneg_of_nonpos hu0.le hq]
  · refine Or.inl ⟨hp,lt_of_not_ge ?_⟩
    intro hq
    nlinarith only [hzero,mul_pos hu' hp,mul_nonneg hu0.le hq]

/-- An open crossing of noncollinear segments gives both strict tests.
    The one nondegeneracy guard is needed: collinear overlap satisfies
    OpenCross but not Opposite. -/
theorem opposite_of_open_cross (a b p q : Plane)
    (hne : side a b p≠0) (H : OpenCross a b p q) :
    Opposite a b p q ∧ Opposite p q a b := by
  obtain ⟨u,v,hu0,hu1,hv0,hv1,he⟩ := H
  have hA := congrArg (side a b) he
  rw [side_interpolate,side_interpolate,side_self_left,side_self_right] at hA
  have hB := congrArg (side p q) he.symm
  rw [side_interpolate,side_interpolate,side_self_left,side_self_right] at hB
  have ha : (1-u)*side a b p+u*side a b q=0 := by simpa only [mul_zero,add_zero] using hA
  have hb : (1-v)*side p q a+v*side p q b=0 := by simpa only [mul_zero,add_zero] using hB
  have ho := opposite_from_affine_zero _ _ _ hu0 hu1 hne ha
  have hne' : side p q a ≠ 0 := by
    intro hz
    have hp0 : side p q b=0 := by
      rw [hz,mul_zero,zero_add] at hb
      exact (mul_eq_zero.mp hb).resolve_left (ne_of_gt hv0)
    have he' := endpoints_difference a b p q
    rw [hz,hp0] at he'
    rcases ho with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith only [he',h1,h2]
  exact ⟨ho,opposite_from_affine_zero _ _ _ hv0 hv1 hne' hb⟩

/-- The two strict determinant tests give a genuine crossing, with no
    lens or distance assumptions. -/
theorem open_cross_of_opposite (a b p q : Plane)
    (HA : Opposite a b p q) (HB : Opposite p q a b) :
    OpenCross a b p q := by
  obtain ⟨u,hu0,hu1,hA⟩ := interpolate_opposite _ _ HA
  obtain ⟨v,hv0,hv1,hB⟩ := interpolate_opposite _ _ HB
  refine ⟨u,v,hu0,hu1,hv0,hv1,?_⟩
  let dx : ℝ := b 0-a 0
  let dy : ℝ := b 1-a 1
  let ex : ℝ := q 0-p 0
  let ey : ℝ := q 1-p 1
  let rx : ℝ := ((1-u)*p 0+u*q 0)-((1-v)*a 0+v*b 0)
  let ry : ℝ := ((1-u)*p 1+u*q 1)-((1-v)*a 1+v*b 1)
  have hdA : dx*ry-dy*rx=0 := by
    dsimp only [dx,dy,rx,ry]
    unfold side at hA
    linear_combination hA
  have hdB : ex*ry-ey*rx=0 := by
    dsimp only [ex,ey,rx,ry]
    unfold side at hB
    linear_combination -hB
  have hDir : dx*ey-dy*ex=side a b q-side a b p := by
    dsimp only [dx,dy,ex,ey]
    unfold side
    ring
  have hDirNe : dx*ey-dy*ex≠0 := by
    rw [hDir]
    rcases HA with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> intro he <;> linarith only [hp,hq,he]
  have hxr : (dx*ey-dy*ex)*rx=0 := by linear_combination ex*hdA-dx*hdB
  have hyr : (dx*ey-dy*ex)*ry=0 := by linear_combination ey*hdA-dy*hdB
  have hxr0 : rx=0 := (mul_eq_zero.mp hxr).resolve_left hDirNe
  have hyr0 : ry=0 := (mul_eq_zero.mp hyr).resolve_left hDirNe
  ext i
  fin_cases i
  · change (1-u)*p 0+u*q 0 = (1-v)*a 0+v*b 0
    exact sub_eq_zero.mp hxr0
  · change (1-u)*p 1+u*q 1 = (1-v)*a 1+v*b 1
    exact sub_eq_zero.mp hyr0

theorem opposite_iff_open_cross (a b p q : Plane) (hne : side a b p≠0) :
    (Opposite a b p q ∧ Opposite p q a b) ↔ OpenCross a b p q :=
  ⟨fun h => open_cross_of_opposite a b p q h.1 h.2, opposite_of_open_cross a b p q hne⟩

/-- Pack the two applications of the same strict diameter lemma. -/
theorem diam_pair_properly_crosses (a b p q : Plane) (D : ℝ)
    (hab_ne : a ≠ b) (hpa_ne : p ≠ a) (hpb_ne : p ≠ b)
    (hqa_ne : q ≠ a) (hqb_ne : q ≠ b)
    (hab : dist a b = D) (hpq : dist p q = D)
    (hpa : dist p a ≤ D) (hpb : dist p b ≤ D)
    (hqa : dist q a ≤ D) (hqb : dist q b ≤ D) :
    OpenCross a b p q := by
  have hD : 0<D := by rw [←hab]; exact dist_pos.mpr hab_ne
  have hpq_ne : p≠q := by
    intro h
    rw [h,dist_self] at hpq
    exact (ne_of_gt hD) hpq.symm
  apply open_cross_of_opposite
  · exact diam_pair_strict_sides a b p q D hab_ne hpa_ne hpb_ne hqa_ne hqb_ne
      hab hpq hpa hpb hqa hqb
  · exact diam_pair_strict_sides p q a b D hpq_ne hpa_ne.symm hqa_ne.symm
      hpb_ne.symm hqb_ne.symm hpq hab
      (by simpa only [dist_comm a p] using hpa)
      (by simpa only [dist_comm a q] using hqa)
      (by simpa only [dist_comm b p] using hpb)
      (by simpa only [dist_comm b q] using hqb)

end BlueP132UniqueD

#print axioms BlueP132UniqueD.diam_pair_strict_sides
#print axioms BlueP132UniqueD.diam_pair_properly_crosses


namespace BlueP132WideChord

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def sd (px py qx qy : R) : R := (px-qx)^2+(py-qy)^2
end BlueP132WideChord
namespace BlueP132WideChord

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem coord_sd_eq_dist_sq (p q : Plane) :
    sd (p 0) (p 1) (q 0) (q 1) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [sd, Real.dist_eq]

end BlueP132WideChord

namespace BlueP132WideChord

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def dot2 (ax ay bx by0 : R) : R := ax*bx+ay*by0
def det2 (ax ay bx by0 : R) : R := ax*by0-ay*bx
def norm2 (ax ay : R) : R := ax^2+ay^2

theorem shell_cone_weights (ax ay bx by0 yx yy t : R) (ht : 0<t)
    (ha : norm2 ax ay=t^2) (hb : norm2 bx by0=t^2)
    (hca : 0≤dot2 ax ay bx by0) (hcb : dot2 ax ay bx by0<t^2)
    (hua : dot2 ax ay bx by0 ≤ dot2 yx yy ax ay)
    (hub : dot2 ax ay bx by0 ≤ dot2 yx yy bx by0)
    (hUa : dot2 yx yy ax ay≤t^2) (hUb : dot2 yx yy bx by0≤t^2) :
    ∃ N A B : R, 0<N ∧ 0≤A ∧ 0≤B ∧
      N*yx=A*ax+B*bx ∧ N*yy=A*ay+B*by0 := by
  let c := dot2 ax ay bx by0
  let e := det2 ax ay bx by0
  let A := det2 yx yy bx by0*e
  let B := det2 ax ay yx yy*e
  have hN : e^2=t^2*t^2-c^2 := by
    calc
      _ = norm2 ax ay*norm2 bx by0-c^2 := by dsimp [e,c,dot2,det2,norm2]; ring
      _ = _ := by rw [ha,hb]
  have he : 0<e^2 := by
    have hp : 0<t^2 := pow_pos ht 2
    have hm : 0<(t^2-c)*(t^2+c) :=
      mul_pos (sub_pos.mpr hcb) (add_pos_of_pos_of_nonneg hp hca)
    nlinarith only [hN,hm]
  have hA : A=dot2 yx yy ax ay*t^2-dot2 yx yy bx by0*c := by
    calc
      _ = dot2 yx yy ax ay*norm2 bx by0-dot2 yx yy bx by0*c := by
        dsimp [A,e,c,dot2,det2,norm2]; ring
      _ = _ := by rw [hb]
  have hB : B=dot2 yx yy bx by0*t^2-dot2 yx yy ax ay*c := by
    calc
      _ = dot2 yx yy bx by0*norm2 ax ay-dot2 yx yy ax ay*c := by
        dsimp [B,e,c,dot2,det2,norm2]; ring
      _ = _ := by rw [ha]
  have ha0 : 0≤A := by
    have h1 := mul_le_mul_of_nonneg_right hua (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right hUb hca
    rw [hA]
    dsimp [c] at *
    nlinarith only [h1,h2]
  have hb0 : 0≤B := by
    have h1 := mul_le_mul_of_nonneg_right hub (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right hUa hca
    rw [hB]
    dsimp [c] at *
    nlinarith only [h1,h2]
  refine ⟨e^2,A,B,he,ha0,hb0,⟨?_,?_⟩⟩
  · dsimp [A,B,e,det2]; ring
  · dsimp [A,B,e,det2]; ring

theorem shell_positive_functional_min_at_endpoint (ax ay bx by0 yx yy t lx ly m : R)
    (ht : 0<t) (hm : 0<m)
    (ha : norm2 ax ay=t^2) (hb : norm2 bx by0=t^2) (hy : norm2 yx yy=t^2)
    (hca : 0≤dot2 ax ay bx by0) (hcb : dot2 ax ay bx by0<t^2)
    (hua : dot2 ax ay bx by0 ≤ dot2 yx yy ax ay)
    (hub : dot2 ax ay bx by0 ≤ dot2 yx yy bx by0)
    (hUa : dot2 yx yy ax ay≤t^2) (hUb : dot2 yx yy bx by0≤t^2)
    (hla : m≤dot2 lx ly ax ay) (hlb : m≤dot2 lx ly bx by0)
    (hly : dot2 lx ly yx yy=m) :
    (yx=ax ∧ yy=ay) ∨ (yx=bx ∧ yy=by0) := by
  obtain ⟨N,A,B,hN,hA,hB,hyx,hyy⟩ :=
    shell_cone_weights ax ay bx by0 yx yy t ht ha hb hca hcb hua hub hUa hUb
  have hlin : N*m = A*dot2 lx ly ax ay+B*dot2 lx ly bx by0 := by
    unfold dot2 at hly ⊢
    linear_combination -(N)*hly+lx*hyx+ly*hyy
  have hAB : A+B≤N := by
    have h1 := mul_le_mul_of_nonneg_left hla hA
    have h2 := mul_le_mul_of_nonneg_left hlb hB
    by_contra hc
    have h3 := mul_lt_mul_of_pos_right (lt_of_not_ge hc) hm
    nlinarith only [hlin,h1,h2,h3]
  have hnorm : (A+B)^2*t^2-2*A*B*(t^2-dot2 ax ay bx by0) = N^2*t^2 := by
    calc
      _ = (A*ax+B*bx)^2+(A*ay+B*by0)^2 := by
        unfold dot2 norm2 at *
        linear_combination -(A^2)*ha-(B^2)*hb
      _ = N^2*t^2 := by
        rw [←hyx,←hyy]
        unfold norm2 at hy
        linear_combination (N^2)*hy
  have hsq : (A+B)^2≤N^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hAB) (show 0≤N+(A+B) by linarith only [hA,hB,hN])
    nlinarith only [hh]
  have hmul : 0≤2*A*B*(t^2-dot2 ax ay bx by0) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) (sub_nonneg.mpr hcb.le)
  have hABN : (A+B)^2 = N^2 := by
    have hts : 0<t^2 := pow_pos ht 2
    by_contra he
    have hstrict := mul_lt_mul_of_pos_right (lt_of_le_of_ne hsq he) hts
    linarith only [hnorm,hmul,hstrict]
  have hsum : A+B=N := by
    by_contra he
    have hl := lt_of_le_of_ne hAB he
    have hp : 0<N+(A+B) := by linarith only [hN,hA,hB]
    have hz := mul_pos (sub_pos.mpr hl) hp
    nlinarith only [hABN,hz]
  have hzero : A=0 ∨ B=0 := by
    by_contra hn
    have ha' : A≠0 := fun e => hn (Or.inl e)
    have hb' : B≠0 := fun e => hn (Or.inr e)
    have hh : 0<2*A*B*(t^2-dot2 ax ay bx by0) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne hA (Ne.symm ha')))
        (lt_of_le_of_ne hB (Ne.symm hb'))) (sub_pos.mpr hcb)
    rw [hsum] at hnorm
    linarith only [hnorm,hh]
  rcases hzero with hA0 | hB0
  · right
    have hBN : B=N := by linarith only [hsum,hA0]
    rw [hA0,hBN,zero_mul,zero_add] at hyx hyy
    exact ⟨mul_left_cancel₀ (ne_of_gt hN) hyx,mul_left_cancel₀ (ne_of_gt hN) hyy⟩
  · left
    have hAN : A=N := by linarith only [hsum,hB0]
    rw [hB0,hAN,zero_mul,add_zero] at hyx hyy
    exact ⟨mul_left_cancel₀ (ne_of_gt hN) hyx,mul_left_cancel₀ (ne_of_gt hN) hyy⟩

end BlueP132WideChord


namespace BlueP132WideChord

theorem shorter_shell_contact_is_one_of_extreme_neighbours
    (o a b w q : Plane) (s D d : ℝ)
    (hs : 0<s) (hD : 0<D) (hwide : D^2≤2*s^2) (hd0 : 0≤d) (hds : d≤s)
    (ha : dist a o=s) (hb : dist b o=s) (hw : dist w o=s)
    (hAB : dist a b=D) (hWA : dist w a≤D) (hWB : dist w b≤D)
    (hne : q≠o) (hQW : dist q w=d) (hQA : dist q a≤d) (hQB : dist q b≤d) :
    w=a ∨ w=b := by
  let X (v : Plane) := v 0-o 0
  let Y (v : Plane) := v 1-o 1
  have hSq {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith only [hx,hxy])
    nlinarith only [hh]
  have hR (v : Plane) : norm2 (X v) (Y v)=dist v o ^ 2 := by
    simpa only [norm2,X,Y,sd] using coord_sd_eq_dist_sq v o
  have hdist (u v : Plane) : (X u-X v)^2+(Y u-Y v)^2=dist u v ^ 2 := by
    rw [←coord_sd_eq_dist_sq]
    unfold X Y sd
    ring
  have hdot (u v : Plane) :
      2*dot2 (X u) (Y u) (X v) (Y v) =
        dist u o ^ 2+dist v o ^ 2-dist u v ^ 2 := by
    rw [← hR u,←hR v,←hdist u v]
    unfold dot2 norm2
    ring
  let c := dot2 (X a) (Y a) (X b) (Y b)
  let m := dot2 (X q) (Y q) (X w) (Y w)
  have hc : 2*c=2*s^2-D^2 := by
    change 2*dot2 (X a) (Y a) (X b) (Y b)=_
    rw [hdot,ha,hb,hAB]
    ring
  have hm : 2*m=dist q o ^ 2+s^2-d^2 := by
    change 2*dot2 (X q) (Y q) (X w) (Y w)=_
    rw [hdot,hw,hQW]
  have hm0 : 0<m := by
    have hh := pow_pos (dist_pos.mpr hne) 2
    linarith only [hm,hh,hSq hd0 hds]
  have hc0 : 0≤c := by linarith only [hc,hwide]
  have hc1 : c<s^2 := by linarith only [hc,pow_pos hD 2]
  have hdot_bounds (u v : Plane) (hu : dist u o=s) (hv : dist v o=s) (h : dist u v≤D) :
      c ≤ dot2 (X u) (Y u) (X v) (Y v) ∧ dot2 (X u) (Y u) (X v) (Y v) ≤ s^2 := by
    have hh := hdot u v
    rw [hu,hv] at hh
    have hh' := hSq dist_nonneg h
    exact ⟨by linarith only [hh,hh',hc],by linarith only [hh,sq_nonneg (dist u v)]⟩
  have hL (v : Plane) (hv : dist v o=s) (h : dist q v≤d) :
      m≤dot2 (X q) (Y q) (X v) (Y v) := by
    have hh := hdot q v
    rw [hv] at hh
    have hh' := hSq dist_nonneg h
    linarith only [hh,hh',hm]
  have hEq (u v : Plane) (h : X u=X v ∧ Y u=Y v) : u=v := by
    have h0 : u 0=v 0 := by
      have hh := h.1
      change u 0-o 0=v 0-o 0 at hh
      linarith only [hh]
    have h1 : u 1=v 1 := by
      have hh := h.2
      change u 1-o 1=v 1-o 1 at hh
      linarith only [hh]
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hA := hdot_bounds w a hw ha hWA
  have hB := hdot_bounds w b hw hb hWB
  have hh := shell_positive_functional_min_at_endpoint (X a) (Y a) (X b) (Y b) (X w) (Y w)
    s (X q) (Y q) m hs hm0 (by rw [hR,ha]) (by rw [hR,hb]) (by rw [hR,hw]) hc0 hc1
    hA.1 hB.1 hA.2 hB.2 (hL a ha hQA) (hL b hb hQB) rfl
  exact hh.imp (hEq w a) (hEq w b)

end BlueP132WideChord
#print axioms BlueP132WideChord.shorter_shell_contact_is_one_of_extreme_neighbours


namespace BlueP132WideChord

/-- An equal-D witness outside the shorter contact circle is opposite both
    bisected contacts, hence too far from every third contact in the same arc. -/
theorem shared_long_witness_forces_third_long
    (S D x y u v a b c d : ℝ) (hS : 0 < S) (hSD : S < D)
    (hx : norm2 x y = S^2) (hu : norm2 u v = S^2)
    (hc : norm2 c d = S^2) (ha : norm2 a b ≤ S^2)
    (hsep : 0 < norm2 (x-u) (y-v))
    (hxu : 0 < dot2 x y u v) (hxc : 0 < dot2 x y c d)
    (huc : 0 < dot2 u v c d)
    (hax : sd a b x y = D^2) (hau : sd a b u v = D^2) :
    S^2 < sd a b c d := by
  have he : dot2 a b (x-u) (y-v) = 0 := by
    unfold sd at hax hau
    unfold norm2 at hx hu
    unfold dot2
    linear_combination (1/2 : ℝ)*(hx-hu-hax+hau)
  have hf : dot2 (x+u) (y+v) (x-u) (y-v) = 0 := by
    unfold norm2 at hx hu
    unfold dot2
    linear_combination hx-hu
  let X := x+u
  let Y := y+v
  let N := norm2 X Y
  let C := dot2 a b X Y
  have hNexpr : N = 2*(S^2 + dot2 x y u v) := by
    dsimp [N,X,Y,norm2,dot2]
    unfold norm2 at hx hu
    linear_combination hx+hu
  have hs2 : 0 < S^2 := pow_pos hS _
  have hSN : S^2 < N := by linarith
  have hN : 0 < N := lt_trans hs2 hSN
  have hdet : det2 a b X Y = 0 := by
    have hx1 : det2 a b X Y * (x-u) = 0 := by
      dsimp [X,Y,det2]
      unfold dot2 at he hf
      linear_combination (y+v)*he-b*hf
    have hy1 : det2 a b X Y * (y-v) = 0 := by
      dsimp [X,Y,det2]
      unfold dot2 at he hf
      linear_combination a*hf-(x+u)*he
    rcases mul_eq_zero.mp hx1 with h | h
    · exact h
    rcases mul_eq_zero.mp hy1 with hi | hi
    · exact hi
    · unfold norm2 at hsep
      rw [h,hi] at hsep
      norm_num at hsep
  have haN : N*a = C*X := by
    dsimp [N,C,norm2,dot2]
    unfold det2 at hdet
    linear_combination Y*hdet
  have hbN : N*b = C*Y := by
    dsimp [N,C,norm2,dot2]
    unfold det2 at hdet
    linear_combination -X*hdet
  let L := C/N
  have hlMul : L*N = C := div_mul_cancel₀ C hN.ne'
  have haL : a = L*X := by
    apply mul_left_cancel₀ hN.ne'
    calc
      N*a = C*X := haN
      _ = N*(L*X) := by rw [← hlMul]; ring
  have hbL : b = L*Y := by
    apply mul_left_cancel₀ hN.ne'
    calc
      N*b = C*Y := hbN
      _ = N*(L*Y) := by rw [← hlMul]; ring
  have hnq : norm2 a b = L^2*N := by
    rw [haL,hbL]
    dsimp [N,norm2]
    ring
  have hL1 : L ≤ 1 := by
    by_contra! h
    have hh : 0 < (L-1)*(L+1) := mul_pos (by linarith) (by linarith)
    have hprod : 0 < ((L-1)*(L+1))*N := mul_pos hh hN
    rw [hnq] at ha
    nlinarith
  have hL0 : L < 0 := by
    by_contra! h0
    have hnn : 0 ≤ (L*(1-L))*N := mul_nonneg (mul_nonneg h0 (by linarith)) hN.le
    have hdot : dot2 a b x y = L*(S^2+dot2 x y u v) := by
      rw [haL,hbL]
      dsimp [X,Y,dot2]
      unfold norm2 at hx
      linear_combination L*hx
    have hax' : sd a b x y = norm2 a b + norm2 x y - 2*dot2 a b x y := by
      dsimp [sd,norm2,dot2]
      ring
    rw [hax,hnq,hx,hdot] at hax'
    have hDv : S^2 < D^2 := by
      nlinarith [mul_pos (sub_pos.mpr hSD) (show 0 < D+S by linarith)]
    have hscale : D^2 = S^2 + (L^2-L)*N := by
      linear_combination hax' + L*hNexpr
    nlinarith
  have hdot : dot2 a b c d = L*(dot2 x y c d + dot2 u v c d) := by
    rw [haL,hbL]
    dsimp [X,Y,dot2]
    ring
  have hcNeg : dot2 a b c d < 0 := by
    rw [hdot]
    exact mul_neg_of_neg_of_pos hL0 (by linarith)
  have hdist : sd a b c d = norm2 a b + norm2 c d - 2*dot2 a b c d := by
    dsimp [sd,norm2,dot2]
    ring
  have hna : 0 ≤ norm2 a b := by dsimp [norm2]; positivity
  rw [hc] at hdist
  linarith

end BlueP132WideChord

#print axioms BlueP132WideChord.shared_long_witness_forces_third_long

namespace BlueP132V1Assembly

open BlueP132WideChord (dot2 norm2 sd)

theorem Geometry.common_red_parent_forces_third_diameter
    {A : Finset Plane} {D s t : ℝ} {z a b p c x y w : Plane}
    (G : Geometry A D s t z a b)
    (hc : c ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A) (hxy : x ≠ y)
    (hpc : dist p c ≤ s) (hpx : dist p x = s) (hpy : dist p y = s)
    (hpw : dist p w = s) (hcx : dist c x = D) (hcy : dist c y = D) :
    dist c w = D := by
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  have hm := mul_pos (sub_pos.mpr G.third_lt) (by linarith only [G.third_lt,ht] : 0 < s+t)
  have hgap : D^2 < 2*s^2 := by nlinarith only [hm,G.wide]
  have shifted (u v : Plane) :
      sd (u 0-p 0) (u 1-p 1) (v 0-p 0) (v 1-p 1) = dist u v ^ 2 := by
    rw [← BlueP132WideChord.coord_sd_eq_dist_sq]
    unfold sd
    ring
  have hnorm (u : Plane) : norm2 (u 0-p 0) (u 1-p 1) = dist p u ^ 2 := by
    rw [dist_comm p u, ← BlueP132WideChord.coord_sd_eq_dist_sq]
    rfl
  have hdot (u v : Plane) (hu : u ∈ A) (hv : v ∈ A)
      (hpu : dist p u = s) (hpv : dist p v = s) :
      0 < dot2 (u 0-p 0) (u 1-p 1) (v 0-p 0) (v 1-p 1) := by
    have hab' : dist u v ≤ D := by
      by_cases h : u = v
      · subst v
        simpa using (positive_radius G.diam_mem).le
      · exact pair_len_le G hu hv h
    have hdist := BlueP132BFrame.sq_le_of_dist_le hab'
    have hu' := (hnorm u).trans (congrArg (fun k : ℝ => k^2) hpu)
    have hv' := (hnorm v).trans (congrArg (fun k : ℝ => k^2) hpv)
    unfold sd at shifted
    have hs' := shifted u v
    unfold norm2 at hu' hv'
    unfold dot2
    nlinarith only [hu',hv',hs',hdist,hgap]
  have hsep : 0 < norm2 (x 0-p 0-(y 0-p 0)) (x 1-p 1-(y 1-p 1)) := by
    change 0 < sd (x 0-p 0) (x 1-p 1) (y 0-p 0) (y 1-p 1)
    rw [shifted]
    exact sq_pos_of_pos (dist_pos.mpr hxy)
  have hgt := BlueP132WideChord.shared_long_witness_forces_third_long
    s D (x 0-p 0) (x 1-p 1) (y 0-p 0) (y 1-p 1)
    (c 0-p 0) (c 1-p 1) (w 0-p 0) (w 1-p 1) hs G.blue_lt
    ((hnorm x).trans (congrArg (fun k : ℝ => k^2) hpx))
    ((hnorm y).trans (congrArg (fun k : ℝ => k^2) hpy))
    ((hnorm w).trans (congrArg (fun k : ℝ => k^2) hpw))
    ((hnorm c).trans_le (BlueP132BFrame.sq_le_of_dist_le hpc))
    hsep (hdot x y hx hy hpx hpy) (hdot x w hx hw hpx hpw)
    (hdot y w hy hw hpy hpw)
    ((shifted c x).trans (congrArg (fun k : ℝ => k^2) hcx))
    ((shifted c y).trans (congrArg (fun k : ℝ => k^2) hcy))
  rw [shifted c w] at hgt
  have hlong : s < dist c w := by
    by_contra! h
    exact (not_lt_of_ge (BlueP132BFrame.sq_le_of_dist_le h)) hgt
  have hcw : c ≠ w := by
    intro he
    subst w
    rw [dist_self] at hlong
    exact (not_lt_of_ge hs.le) hlong
  by_contra hd
  exact (not_lt_of_ge (G.non_diameter_dist_le_blue hc hw hcw hd)) hlong

theorem Geometry.common_anchor_not_blue_to_own_fan
    {A : Finset Plane} {D s t : ℝ} {z a b p u : Plane}
    (G : Geometry A D s t z a b)
    (hpa : dist p a = s) (hpb : dist p b = s) (hu : u ∈ redFan A D a b) :
    dist p u ≠ s := by
  intro hpu
  obtain ⟨hu,hub,hau⟩ := Finset.mem_filter.mp hu
  have hh := G.common_red_parent_forces_third_diameter G.a_mem G.b_mem hu G.a_mem
    (Ne.symm hub) hpa.le hpb hpu hpa G.ab hau
  rw [dist_self] at hh
  exact (ne_of_gt (positive_radius G.diam_mem)) hh.symm

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.common_red_parent_forces_third_diameter
#print axioms BlueP132V1Assembly.Geometry.common_anchor_not_blue_to_own_fan


-- P132 B, odd-ring pendant-overlap charge. No run/oddness hypotheses are
-- necessary for this part. Suggested import: Mathlib.Data.Finset.Card (and
-- Mathlib.Data.Fintype.Basic if not already available).
namespace BlueP132RingCharges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of directed transitions from active to inactive along step +3. -/
def stepThreeFalls (next : Equiv.Perm V) (active : Finset V) : Finset V :=
  Finset.univ.filter (fun j => j ∈ active ∧ next (next (next j)) ∉ active)

/-- Charging an overlap interface at i. If next i (right parent) is occupied,
charge that parent. Otherwise the old ring point next(next i) is the right
endpoint; the required geometric prohibition says it is inactive.
The blocked-chord condition then gives an active → inactive step +3
beginning at next.symm i. Each of the two charging maps is injective. -/
theorem overlap_card_le (next : Equiv.Perm V) (occupied active overlap : Finset V)
    (hPendant : ∀ i ∈ overlap, i ∈ occupied ∨ next i ∈ occupied)
    (hBlocked : ∀ i ∈ overlap, next.symm i ∈ active ∨ next (next i) ∈ active)
    (hRight : ∀ i ∈ overlap, i ∈ occupied → next i ∉ occupied →
      next (next i) ∉ active) :
    overlap.card ≤ occupied.card + (stepThreeFalls next active).card := by
  let toParent := overlap.filter (fun i => next i ∈ occupied)
  let toFall := overlap.filter (fun i => next i ∉ occupied)
  have hParent : toParent.image next ⊆ occupied := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hi).2
  have hFall : toFall.image next.symm ⊆ stepThreeFalls next active := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hUnocc⟩ := Finset.mem_filter.mp hi
    have hLeft : i ∈ occupied := (hPendant i hi).resolve_right hUnocc
    have hInact : next (next i) ∉ active := hRight i hi hLeft hUnocc
    have hAct : next.symm i ∈ active := (hBlocked i hi).resolve_right hInact
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hAct, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hInact
  have hPCard : toParent.card ≤ occupied.card := by
    calc
      toParent.card = (toParent.image next).card :=
        (Finset.card_image_of_injective _ next.injective).symm
      _ ≤ occupied.card := Finset.card_le_card hParent
  have hFCard : toFall.card ≤ (stepThreeFalls next active).card := by
    calc
      toFall.card = (toFall.image next.symm).card :=
        (Finset.card_image_of_injective _ next.symm.injective).symm
      _ ≤ (stepThreeFalls next active).card := Finset.card_le_card hFall
  have hUnion : toParent ∪ toFall = overlap := by
    apply Finset.ext
    intro i
    by_cases hi : next i ∈ occupied <;> simp [toParent, toFall, hi]
  calc
    overlap.card = (toParent ∪ toFall).card := by rw [hUnion]
    _ ≤ toParent.card + toFall.card := Finset.card_union_le _ _
    _ ≤ occupied.card + (stepThreeFalls next active).card := Nat.add_le_add hPCard hFCard

/-- The two missing-ring-chord selectors of an interface i. -/
def blocked (next : Equiv.Perm V) (active : Finset V) : Finset V :=
  Finset.univ.filter (fun i => next.symm i ∈ active ∨ next (next i) ∈ active)

/-- Exact F∩G formulation from the odd-ring manuscript. -/
theorem pendant_blocked_card (next : Equiv.Perm V) (occupied active pendant : Finset V)
    (hPendant : ∀ i ∈ pendant, i ∈ occupied ∨ next i ∈ occupied)
    (hRight : ∀ i ∈ pendant, i ∈ occupied → next i ∉ occupied →
      next (next i) ∉ active) :
    (pendant ∩ blocked next active).card ≤
      occupied.card + (stepThreeFalls next active).card := by
  apply overlap_card_le next occupied active (pendant ∩ blocked next active)
  · intro i hi
    exact hPendant i (Finset.mem_inter.mp hi).1
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  · intro i hi
    exact hRight i (Finset.mem_inter.mp hi).1

end BlueP132RingCharges

#print axioms BlueP132RingCharges.pendant_blocked_card

/- Exact red-cycle exclusion. Offline draft.
   Append after the checked Geometry/HasOddRedCycle and red-red side modules
   in the same Lean file (the side interpolation helper is original private
   source in BlueP132UniqueD). No additional axioms. -/
namespace BlueP132UniqueD

/-- If segments b--c and d--a meet strictly inside both, c and d
    must have equal strict positive-side truth values relative to a--b. -/
theorem same_side_of_adjacent_open_cross (a b c d : Plane) (H : OpenCross b c d a) :
    (0 < side a b d) ↔ (0 < side a b c) := by
  obtain ⟨u,v,hu0,hu1,hv0,hv1,he⟩ := H
  have h := congrArg (side a b) he
  simp only [side_interpolate,side_self_left,side_self_right,mul_zero,add_zero,zero_add] at h
  have hu : 0 < 1-u := sub_pos.mpr hu1
  constructor
  · intro hd
    by_contra! hc
    nlinarith only [h,mul_pos hu hd,mul_nonpos_of_nonneg_of_nonpos hv0.le hc]
  · intro hc
    by_contra! hd
    nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos hu.le hd,mul_pos hv0 hc]

end BlueP132UniqueD

namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side diam_pair_strict_sides diam_pair_properly_crosses
  same_side_of_adjacent_open_cross)

/-- A checked geometry interface for arbitrary points of A, including x=y. -/
theorem Geometry.pair_dist_le_diameter
    {A : Finset Plane} {D s t : ℝ} {z a b x y : Plane}
    (G : Geometry A D s t z a b) (hx : x∈A) (hy : y∈A) : dist x y≤D := by
  by_cases hxy : x=y
  · have h0 : 0≤D := by rw [←G.ab]; exact dist_nonneg
    simpa [hxy] using h0
  · apply G.diam_max
    unfold radii
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩

/-- The generic finite red graph on this point set admits no even simple red
    cycle. Its exact indexing is the same as HasOddRedCycle. -/
theorem no_even_red_cycle
    (A : Finset Plane) (D : ℝ)
    (hdiam : ∀ x∈A, ∀ y∈A, dist x y≤D)
    (n : ℕ) (hn4 : 4≤n) (heven : n%2=0)
    (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D) : False := by
  have hn : 0<n := by omega
  let pt (k : ℕ) := v ⟨k%n,Nat.mod_lt _ hn⟩
  have member (k : ℕ) : pt k∈A := hmem _
  have distinct (j k : ℕ) (hj : j<n) (hk : k<n) (hne : j≠k) : pt j≠pt k := by
    intro h
    have he := congrArg Fin.val (hinj h)
    change j%n = k%n at he
    rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at he
    exact hne he
  have hstep (k : ℕ) (hk : k<n) : dist (pt k) (pt (k+1))=D := by
    have hfi : fnext (⟨k%n,Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(k+1)%n,Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      change (k%n+1)%n=(k+1)%n
      rw [Nat.mod_eq_of_lt hk]
    simpa only [pt,hfi] using hred (⟨k%n,Nat.mod_lt _ hn⟩ : Fin n)
  have hwrap : pt n = pt 0 := by
    simp only [pt,Nat.mod_self,Nat.zero_mod]
  have lastEdge : dist (pt (n-1)) (pt 0)=D := by
    have h := hstep (n-1) (by omega)
    have he : n-1+1=n := by omega
    rw [he,hwrap] at h
    exact h
  let P (k : ℕ) : Prop := 0 < side (pt 0) (pt 1) (pt k)
  have flip (k : ℕ) (hk : k+3<n) : P (k+3) ↔ ¬ P (k+2) := by
    have ho := diam_pair_strict_sides (pt 0) (pt 1) (pt (k+2)) (pt (k+3)) D
      (distinct 0 1 (by omega) (by omega) (by omega))
      (distinct (k+2) 0 (by omega) (by omega) (by omega))
      (distinct (k+2) 1 (by omega) (by omega) (by omega))
      (distinct (k+3) 0 (by omega) (by omega) (by omega))
      (distinct (k+3) 1 (by omega) (by omega) (by omega))
      (hstep 0 (by omega)) (hstep (k+2) (by omega))
      (hdiam _ (member _) _ (member _)) (hdiam _ (member _) _ (member _))
      (hdiam _ (member _) _ (member _)) (hdiam _ (member _) _ (member _))
    change (0<side (pt 0) (pt 1) (pt (k+3))) ↔
      ¬(0<side (pt 0) (pt 1) (pt (k+2)))
    rcases ho with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨fun h => False.elim ((not_lt_of_ge h1.le) h),
        fun h => False.elim (h h0)⟩
    · exact ⟨fun _ => not_lt_of_ge h0.le, fun _ => h1⟩
  have parity : ∀ k : ℕ, k+2<n → (P (k+2) ↔ if k%2=0 then P 2 else ¬ P 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hI := ih (by omega)
      have hF := flip k (by omega)
      have hs : k.succ+2=k+3 := by omega
      rw [hs]
      by_cases hE : k%2=0
      · have hO : k.succ%2≠0 := by omega
        simp only [if_pos hE] at hI
        rw [if_neg hO]
        exact hF.trans (not_congr hI)
      · have hO : k.succ%2=0 := by omega
        simp only [if_neg hE] at hI
        rw [if_pos hO]
        exact hF.trans ((not_congr hI).trans not_not)
  have hlast := parity (n-3) (by omega)
  have hlastIdx : n-3+2=n-1 := by omega
  have hlastOdd : (n-3)%2≠0 := by omega
  rw [hlastIdx,if_neg hlastOdd] at hlast

  -- In an even cycle v2 and v(n-1) lie on opposite sides of the
  -- directed line v0v1, but red edges v1v2 and v(n-1)v0 cross openly.
  have H := diam_pair_properly_crosses (pt 1) (pt 2) (pt (n-1)) (pt 0) D
    (distinct 1 2 (by omega) (by omega) (by omega))
    (distinct (n-1) 1 (by omega) (by omega) (by omega))
    (distinct (n-1) 2 (by omega) (by omega) (by omega))
    (distinct 0 1 (by omega) (by omega) (by omega))
    (distinct 0 2 (by omega) (by omega) (by omega))
    (hstep 1 (by omega)) lastEdge
    (hdiam _ (member _) _ (member _)) (hdiam _ (member _) _ (member _))
    (hdiam _ (member _) _ (member _)) (hdiam _ (member _) _ (member _))
  have same : P (n-1) ↔ P 2 :=
    same_side_of_adjacent_open_cross (pt 0) (pt 1) (pt 2) (pt (n-1)) H
  have paradox : P 2 ↔ ¬ P 2 := same.symm.trans hlast
  by_cases hp : P 2
  · exact (paradox.mp hp) hp
  · exact hp (paradox.mpr hp)

def HasRedCycle (A : Finset Plane) (D : ℝ) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Plane, Function.Injective v ∧
    (∀ i, v i ∈ A) ∧ ∀ i, dist (v i) (v (fnext i)) = D

/-- A simple cycle in the red graph is automatically odd. The negative
    case is precisely no simple cycle (the red forest branch). -/
theorem Geometry.has_red_cycle_iff_odd
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : HasRedCycle A D ↔ HasOddRedCycle A D := by
  constructor
  · rintro ⟨n,hn,v,hinj,hmem,hred⟩
    have hOdd : Odd n := by
      by_cases h : n%2=0
      · exact False.elim (no_even_red_cycle A D (fun _ hx _ hy => G.pair_dist_le_diameter hx hy)
          n (by omega) h v hinj hmem hred)
      · exact ⟨n/2, by omega⟩
    exact ⟨n,hn,hOdd,v,hinj,hmem,hred⟩
  · rintro ⟨n,hn,_,v,hinj,hmem,hred⟩
    exact ⟨n,hn,v,hinj,hmem,hred⟩

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.no_even_red_cycle
#print axioms BlueP132V1Assembly.Geometry.has_red_cycle_iff_odd
namespace BlueP132V1Assembly
open BlueP132UniqueD (side diam_pair_strict_sides)

/-- An arbitrary red edge cannot be disjoint from an odd red cycle:
    it would divide the vertices into alternating strict sides, inconsistent
    with the cycle closing after an odd number of steps. -/
theorem Geometry.red_edge_meets_odd_ring
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hredpq : dist p q = D)
    {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) (v : Fin n → Plane)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i)) = D) :
    ∃ i, v i = p ∨ v i = q := by
  by_contra hnone
  have hxy : p ≠ q := by
    intro hh
    subst q
    rw [dist_self] at hredpq
    exact (ne_of_gt (positive_radius G.diam_mem)) hredpq.symm
  have nd (i : Fin n) : v i ≠ p ∧ v i ≠ q := by
    exact ⟨fun h => hnone ⟨i,Or.inl h⟩, fun h => hnone ⟨i,Or.inr h⟩⟩
  have hn : 0 < n := by omega
  let pt (k : ℕ) : Plane := v ⟨k % n, Nat.mod_lt _ hn⟩
  have member (k : ℕ) : pt k ∈ A := hmem _
  have dst (k : ℕ) (hk : k < n) : dist (pt k) (pt (k+1)) = D := by
    have he : fnext (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(k+1) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      change (k % n+1) % n = (k+1) % n
      rw [Nat.mod_eq_of_lt hk]
    simpa only [pt,he] using hred (⟨k % n,Nat.mod_lt _ hn⟩ : Fin n)
  let Sign (k : ℕ) : Prop := 0 < side p q (pt k)
  have flip (k : ℕ) (hk : k < n) : Sign (k+1) ↔ ¬ Sign k := by
    have h := diam_pair_strict_sides p q (pt k) (pt (k+1)) D hxy
      (nd _).1 (nd _).2 (nd _).1 (nd _).2 hredpq (dst k hk)
      (G.pair_dist_le_diameter (member _) hp) (G.pair_dist_le_diameter (member _) hq)
      (G.pair_dist_le_diameter (member _) hp) (G.pair_dist_le_diameter (member _) hq)
    change (0 < side p q (pt (k+1))) ↔ ¬ (0 < side p q (pt k))
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨fun h => ((not_lt_of_ge h₂.le) h).elim, fun h => (h h₁).elim⟩
    · exact ⟨fun _ => not_lt_of_ge h₁.le, fun _ => h₂⟩
  have parity : ∀ k : ℕ, k ≤ n → (Sign k ↔ if k % 2 = 0 then Sign 0 else ¬ Sign 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hp' := ih (by omega)
      have ht' := flip k (by omega)
      by_cases h : k % 2 = 0
      · have hh : k.succ % 2 ≠ 0 := by omega
        rw [if_pos h] at hp'
        rw [if_neg hh]
        exact ht'.trans (not_congr hp')
      · have hh : k.succ % 2 = 0 := by omega
        rw [if_neg h] at hp'
        rw [if_pos hh]
        exact ht'.trans ((not_congr hp').trans not_not)
  have ht' := parity n le_rfl
  have hnodd : n % 2 ≠ 0 := by obtain ⟨j,hj⟩ := hodd; omega
  rw [if_neg hnodd] at ht'
  have he : pt n = pt 0 := by simp only [pt,Nat.mod_self,Nat.zero_mod]
  change (0 < side p q (pt n)) ↔ ¬ (0 < side p q (pt 0)) at ht'
  rw [he] at ht'
  by_cases h : 0 < side p q (pt 0)
  · exact ht'.mp h h
  · exact h (ht'.mpr h)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.red_edge_meets_odd_ring
namespace BlueP132UniqueD

theorem short_half_lens_both_strict_sides (a b p q : Plane) (s D : ℝ)
    (hs : 0 < s) (hsD : s < D) (hab : dist a b = D)
    (hpa : dist p a ≤ s) (hpb : dist p b ≤ s)
    (hqa : dist q a ≤ s) (hqb : dist q b ≤ s) (hpq : s ≤ dist p q) :
    Opposite a b p q ∧ Opposite p q a b := by
  have ho := long_pair_crosses_anchor_diameter a b p q s D hs hsD hab hpa hpb hqa hqb hpq
  have hn : side a b p ≠ 0 := by
    rcases ho with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact ne_of_gt hp
    · exact ne_of_lt hp
  exact opposite_of_open_cross a b p q hn
    (short_half_lens_properly_crosses a b p q s D hs hsD hab hpa hpb hqa hqb hpq)

end BlueP132UniqueD

namespace BlueP132V1Assembly
open BlueP132UniqueD (side short_half_lens_both_strict_sides)

theorem odd_cycle_no_alternating_predicate (n : ℕ) (hodd : Odd n)
    (Sign : ℕ → Prop) (hclosed : Sign n ↔ Sign 0)
    (hflip : ∀ k < n, Sign (k+1) ↔ ¬ Sign k) : False := by
  have parity : ∀ k : ℕ, k ≤ n → (Sign k ↔ if k % 2 = 0 then Sign 0 else ¬ Sign 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have ht := hflip k (by omega)
      by_cases h : k % 2 = 0
      · have hh : k.succ % 2 ≠ 0 := by omega
        rw [if_pos h] at hp
        rw [if_neg hh]
        exact ht.trans (not_congr hp)
      · have hh : k.succ % 2 = 0 := by omega
        rw [if_neg h] at hp
        rw [if_pos hh]
        exact ht.trans ((not_congr hp).trans not_not)
  have hu := parity n le_rfl
  have hnodd : n % 2 ≠ 0 := by obtain ⟨i,hi⟩ := hodd; omega
  rw [if_neg hnodd] at hu
  have hbad := hclosed.symm.trans hu
  by_cases h : Sign 0
  · exact hbad.mp h h
  · exact h (hbad.mpr h)

/-- A pair both of whose endpoints are within s of all ring vertices
    cannot be a blue edge: it would cut all the red sides of the odd ring. -/
theorem no_long_pair_outside_odd_ring
    {D s : ℝ} {p q : Plane} (hs : 0 < s) (hsD : s < D)
    {n : ℕ} (hn : 0 < n) (hodd : Odd n) (v : Fin n → Plane)
    (hred : ∀ i, dist (v i) (v (fnext i)) = D)
    (hp : ∀ i, dist p (v i) ≤ s) (hq : ∀ i, dist q (v i) ≤ s) :
    dist p q < s := by
  by_contra! hb
  let idx (k : ℕ) : Fin n := ⟨k % n,Nat.mod_lt _ hn⟩
  let pt (k : ℕ) : Plane := v (idx k)
  let Sign (k : ℕ) : Prop := 0 < side p q (pt k)
  have hc : Sign n ↔ Sign 0 := by
    simp only [Sign,pt,idx,Nat.mod_self,Nat.zero_mod]
  apply odd_cycle_no_alternating_predicate n hodd Sign hc
  intro k hk
  have he : fnext (idx k) = idx (k+1) := by
    apply Fin.ext
    change (k % n+1) % n = (k+1) % n
    rw [Nat.mod_eq_of_lt hk]
  have hkred := hred (idx k)
  rw [he] at hkred
  have h := (short_half_lens_both_strict_sides (pt k) (pt (k+1)) p q s D hs hsD
    hkred (hp _) (hp _) (hq _) (hq _) hb).2
  change (0 < side p q (pt (k+1))) ↔ ¬ (0 < side p q (pt k))
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨fun h => ((not_lt_of_ge h₂.le) h).elim, fun h => (h h₁).elim⟩
  · exact ⟨fun _ => not_lt_of_ge h₁.le, fun _ => h₂⟩

end BlueP132V1Assembly

#print axioms BlueP132UniqueD.short_half_lens_both_strict_sides
#print axioms BlueP132V1Assembly.no_long_pair_outside_odd_ring
namespace BlueP132WideChord

/-- If a short-circle point q sees two red children of one parent at the
    same distance s, it cannot have a diameter edge to any other red child. -/
theorem same_red_parent_two_blue_forbids_long_to_fan
    (D s qx qy bx by₀ cx cy wx wy : ℝ)
    (hD : 0 < D) (hs : 0 < s) (hsD : s < D)
    (hB : norm2 bx by₀ = D^2) (hC : norm2 cx cy = D^2) (hW : norm2 wx wy = D^2)
    (hQ : norm2 qx qy ≤ s^2) (hBC : 0 < norm2 (bx-cx) (by₀-cy))
    (hqb : sd qx qy bx by₀ = s^2) (hqc : sd qx qy cx cy = s^2)
    (hbc : sd bx by₀ cx cy ≤ D^2)
    (hbw : sd bx by₀ wx wy ≤ D^2) (hcw : sd cx cy wx wy ≤ D^2) :
    sd qx qy wx wy < D^2 := by
  let X := bx+cx
  let Y := by₀+cy
  let N := norm2 X Y
  let M := dot2 qx qy X Y
  have hN' : N = 4*D^2-sd bx by₀ cx cy := by
    dsimp [N,X,Y,norm2,sd]
    unfold norm2 at hB hC
    linear_combination 2*hB+2*hC
  have hN : 0 < N := by nlinarith only [hN',hbc,sq_pos_of_pos hD]
  have e : dot2 qx qy (bx-cx) (by₀-cy) = 0 := by
    unfold norm2 at hB hC
    unfold sd at hqb hqc
    unfold dot2
    linear_combination (1/2 : ℝ)*(hB-hC-hqb+hqc)
  have f : dot2 X Y (bx-cx) (by₀-cy) = 0 := by
    dsimp [X,Y,dot2]
    unfold norm2 at hB hC
    linear_combination hB-hC
  have hdet : det2 qx qy X Y = 0 := by
    have h₁ : det2 qx qy X Y*(bx-cx) = 0 := by
      unfold det2
      unfold dot2 at e f
      linear_combination Y*e-qy*f
    have h₂ : det2 qx qy X Y*(by₀-cy) = 0 := by
      unfold det2
      unfold dot2 at e f
      linear_combination qx*f-X*e
    rcases mul_eq_zero.mp h₁ with h | h
    · exact h
    rcases mul_eq_zero.mp h₂ with h' | h'
    · exact h'
    · unfold norm2 at hBC
      simp [h,h'] at hBC
  have hNQx : N*qx = M*X := by
    unfold det2 at hdet
    dsimp [N,M,norm2,dot2]
    linear_combination Y*hdet
  have hNQy : N*qy = M*Y := by
    unfold det2 at hdet
    dsimp [N,M,norm2,dot2]
    linear_combination -X*hdet
  let L := M/N
  have hLN : L*N = M := div_mul_cancel₀ M hN.ne'
  have hx : qx = L*X := by
    apply mul_left_cancel₀ hN.ne'
    calc
      N*qx = M*X := hNQx
      _ = N*(L*X) := by rw [← hLN]; ring
  have hy : qy = L*Y := by
    apply mul_left_cancel₀ hN.ne'
    calc
      N*qy = M*Y := hNQy
      _ = N*(L*Y) := by rw [← hLN]; ring
  have hM' : M = norm2 qx qy+D^2-s^2 := by
    dsimp [M,X,Y,dot2,norm2]
    unfold sd at hqb hqc
    unfold norm2 at hB hC
    linear_combination (1/2 : ℝ)*(hB+hC-hqb-hqc)
  have hDs := mul_pos (sub_pos.mpr hsD) (by linarith only [hs,hD] : 0 < D+s)
  have hQ0 : 0 ≤ norm2 qx qy := by unfold norm2; positivity
  have hL : 0 < L := div_pos (by nlinarith only [hM',hDs,hQ0]) hN
  have hD2 : 0 < D^2 := sq_pos_of_pos hD
  have hML : M ≤ D^2 := by linarith only [hM',hQ]
  have hboundQ : norm2 qx qy ≤ L*D^2 := by
    have heq : norm2 qx qy = L*(L*N) := by rw [hx,hy]; dsimp only [N,norm2]; ring
    rw [heq,hLN]
    exact mul_le_mul_of_nonneg_left hML hL.le
  have hBW : D^2 ≤ 2*dot2 bx by₀ wx wy := by
    unfold sd at hbw
    unfold dot2
    unfold norm2 at hB hW
    nlinarith only [hB,hW,hbw]
  have hCW : D^2 ≤ 2*dot2 cx cy wx wy := by
    unfold sd at hcw
    unfold dot2
    unfold norm2 at hC hW
    nlinarith only [hC,hW,hcw]
  have hboundW : L*D^2 ≤ dot2 qx qy wx wy := by
    have heq : dot2 qx qy wx wy = L*(dot2 bx by₀ wx wy+dot2 cx cy wx wy) := by
      rw [hx,hy]
      dsimp [X,Y,dot2]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hBW,hCW]) hL.le
  unfold sd dot2 norm2 at *
  nlinarith only [hW,hboundQ,hboundW,mul_pos hL hD2]

end BlueP132WideChord

#print axioms BlueP132WideChord.same_red_parent_two_blue_forbids_long_to_fan
/- Odd red ring has at most one red attachment from an outside point.
   Offline Lean draft. Append after the checked fnext/no_even_red_cycle.
   Finite rotation uses one conditional subtraction, so the proof does
   not require reasoning about an unknown modulus in omega. -/
namespace BlueP132V1Assembly
open scoped Classical

theorem fnext_val_cases {n : ℕ} (i : Fin n) :
    (fnext i).val = if i.val+1<n then i.val+1 else 0 := by
  have hi := i.isLt
  change (i.val+1)%n = _
  by_cases h : i.val+1<n
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · have he : i.val+1=n := by omega
    rw [if_neg h,he,Nat.mod_self]

/-- Rotate ordinary cycle numbering to start at i. Both i and k are
    strictly below n, so there is at most one subtraction of n. -/
def ringRotate {n : ℕ} (i k : Fin n) : Fin n :=
  if h : i.val+k.val<n then ⟨i.val+k.val,h⟩
  else ⟨i.val+k.val-n, by have hi := i.isLt; have hk := k.isLt; omega⟩

theorem ringRotate_val {n : ℕ} (i k : Fin n) :
    (ringRotate i k).val =
      if i.val+k.val<n then i.val+k.val else i.val+k.val-n := by
  by_cases h : i.val+k.val<n <;> simp [ringRotate,h]

theorem ringRotate_injective {n : ℕ} (i : Fin n) :
    Function.Injective (ringRotate i) := by
  intro k l h
  have hi := i.isLt
  have hk := k.isLt
  have hl := l.isLt
  have he := congrArg Fin.val h
  simp only [ringRotate_val] at he
  apply Fin.ext
  by_cases h1 : i.val+k.val<n <;> by_cases h2 : i.val+l.val<n <;>
    simp [h1,h2] at he <;> omega

theorem ringRotate_zero {n : ℕ} (i j : Fin n) (hj : j.val=0) :
    ringRotate i j = i := by
  apply Fin.ext
  rw [ringRotate_val,hj,add_zero,if_pos i.isLt]

/-- Rotate then take the cyclic successor = take the next offset then
    rotate. The offset itself is not wrapping here. -/
theorem ringRotate_step {n : ℕ} (i k l : Fin n) (hl : l.val=k.val+1) :
    ringRotate i l = fnext (ringRotate i k) := by
  have hi := i.isLt
  have hk := k.isLt
  have ht := l.isLt
  apply Fin.ext
  simp only [fnext_val_cases,ringRotate_val,hl]
  by_cases hk0 : i.val+k.val<n
  · rw [if_pos hk0]
    by_cases hk1 : i.val+(k.val+1)<n
    · rw [if_pos hk1]
      first | omega | (rw [if_pos (by omega : i.val+k.val+1<n)] <;> omega)
    · rw [if_neg hk1]
      first | omega | (rw [if_neg (by omega : ¬ i.val+k.val+1<n)] <;> omega)
  · rw [if_neg hk0]
    have hk1 : ¬i.val+(k.val+1)<n := by omega
    have hk2 : i.val+k.val-n+1<n := by omega
    rw [if_neg hk1,if_pos hk2]
    omega

/-- Between two distinct indices of an odd ring, one orientation
    goes through a positive even number of ring edges. -/
theorem choose_even_ring_arc {n : ℕ} (hn : Odd n) (i j : Fin n) (hne : i≠j) :
    ∃ a b d : Fin n, ((a=i ∧ b=j) ∨ (a=j ∧ b=i)) ∧
      0<d.val ∧ d.val%2=0 ∧ ringRotate a d=b := by
  obtain ⟨h,hn'⟩ := hn
  have hnmod : n%2=1 := by omega
  have sorted (a b : Fin n) (hab : a.val<b.val) :
      ∃ p q d : Fin n, ((p=a ∧ q=b) ∨ (p=b ∧ q=a)) ∧
        0<d.val ∧ d.val%2=0 ∧ ringRotate p d=q := by
    have ha := a.isLt
    have hb := b.isLt
    let e : ℕ := b.val-a.val
    have he0 : 0<e := by dsimp only [e]; omega
    have hel : e<n := by dsimp only [e]; omega
    by_cases he : e%2=0
    · refine ⟨a,b,⟨e,hel⟩,Or.inl ⟨rfl,rfl⟩,he0,he,?_⟩
      apply Fin.ext
      have H : a.val+e<n := by dsimp only [e]; omega
      change (ringRotate a (⟨e,hel⟩ : Fin n)).val = b.val
      rw [ringRotate_val]
      change (if a.val+e<n then a.val+e else a.val+e-n) = b.val
      rw [if_pos H]
      dsimp only [e]
      omega
    · have hl : n-e<n := by omega
      refine ⟨b,a,⟨n-e,hl⟩,Or.inr ⟨rfl,rfl⟩,?_,?_,?_⟩
      · change 0 < n-e
        omega
      · change (n-e) % 2 = 0
        omega
      apply Fin.ext
      have H : ¬b.val+(n-e)<n := by dsimp only [e]; omega
      change (ringRotate b (⟨n-e,hl⟩ : Fin n)).val = a.val
      rw [ringRotate_val]
      change (if b.val+(n-e)<n then b.val+(n-e) else b.val+(n-e)-n) = a.val
      rw [if_neg H]
      dsimp only [e]
      omega
  have hval : i.val≠j.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hval with hh | hh
  · exact sorted i j hh
  · obtain ⟨a,b,d,H,H0,H2,Harc⟩ := sorted j i hh
    exact ⟨a,b,d,H.elim Or.inr Or.inl,H0,H2,Harc⟩

/-- General certificate: an external point closing a positive even
    forward arc makes a simple even red cycle of length d.val+2. -/
theorem even_arc_exterior_impossible
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A, ∀ q∈A, dist p q≤D)
    {n : ℕ} (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (a d : Fin n) (hd0 : 0<d.val) (hd2 : d.val%2=0)
    (x : Plane) (hx : x∈A) (hout : ∀ i, x≠v i)
    (hxa : dist x (v a)=D) (hxb : dist x (v (ringRotate a d))=D) : False := by
  have hd := d.isLt
  let w (k : Fin (d.val+2)) : Plane :=
    if hk : k.val≤d.val then v (ringRotate a ⟨k.val,by omega⟩) else x
  have onArc (k : Fin (d.val+2)) (hk : k.val≤d.val) :
      w k = v (ringRotate a ⟨k.val,by omega⟩) := by
    simp only [w,dif_pos hk]
  have offArc (k : Fin (d.val+2)) (hk : ¬k.val≤d.val) : w k=x := by
    simp only [w,dif_neg hk]
  have hInj : Function.Injective w := by
    intro k l h
    have hkI := k.isLt
    have hlI := l.isLt
    by_cases hk : k.val≤d.val
    · by_cases hl : l.val≤d.val
      · rw [onArc k hk,onArc l hl] at h
        have hh := ringRotate_injective a (hinj h)
        exact Fin.ext (congrArg (fun i : Fin n => i.val) hh)
      · rw [onArc k hk,offArc l hl] at h
        exact (hout _ h.symm).elim
    · by_cases hl : l.val≤d.val
      · rw [offArc k hk,onArc l hl] at h
        exact (hout _ h).elim
      · exact Fin.ext (by omega)
  have hMem (k : Fin (d.val+2)) : w k∈A := by
    by_cases hk : k.val≤d.val
    · rw [onArc k hk]
      exact hmem _
    · rw [offArc k hk]
      exact hx
  have hRed (k : Fin (d.val+2)) : dist (w k) (w (fnext k))=D := by
    have hkI := k.isLt
    by_cases hk : k.val≤d.val
    · have hnv : (fnext k).val=k.val+1 := by
        rw [fnext_val_cases,if_pos (by omega : k.val+1<d.val+2)]
      by_cases hkl : k.val<d.val
      · have hnOn : (fnext k).val≤d.val := by omega
        rw [onArc k hk,onArc (fnext k) hnOn]
        let j : Fin n := ⟨k.val,by omega⟩
        let l : Fin n := ⟨(fnext k).val,by omega⟩
        change dist (v (ringRotate a j)) (v (ringRotate a l))=D
        rw [ringRotate_step a j l hnv]
        exact hred _
      · have hko : ¬ (fnext k).val≤d.val := by omega
        rw [onArc k hk,offArc (fnext k) hko]
        have hkv : k.val = d.val := by omega
        have hD : (⟨k.val,by omega⟩ : Fin n)=d := Fin.ext hkv
        rw [hD,dist_comm]
        exact hxb
    · have hnv : (fnext k).val=0 := by
        rw [fnext_val_cases,if_neg (by omega : ¬k.val+1<d.val+2)]
      have hOn : (fnext k).val≤d.val := by omega
      rw [offArc k hk,onArc (fnext k) hOn,ringRotate_zero a _ hnv]
      exact hxa
  exact no_even_red_cycle A D hdiam (d.val+2) (by omega) (by omega) w hInj hMem hRed

theorem exterior_has_at_most_one_red_ring_neighbor
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A, ∀ q∈A, dist p q≤D)
    {n : ℕ} (hn : Odd n) (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (x : Plane) (hx : x∈A) (hout : ∀ k, x≠v k) (i j : Fin n)
    (hi : dist x (v i)=D) (hj : dist x (v j)=D) : i=j := by
  by_contra hne
  obtain ⟨a,b,d,H,Hpos,Heven,Hend⟩ := choose_even_ring_arc hn i j hne
  have hxa : dist x (v a)=D := by
    rcases H with ⟨ha,_⟩ | ⟨ha,_⟩
    · simpa only [ha] using hi
    · simpa only [ha] using hj
  have hxb : dist x (v (ringRotate a d))=D := by
    rw [Hend]
    rcases H with ⟨_,hb⟩ | ⟨_,hb⟩
    · simpa only [hb] using hj
    · simpa only [hb] using hi
  exact even_arc_exterior_impossible A D hdiam v hinj hmem hred a d Hpos Heven x hx hout hxa hxb

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.exterior_has_at_most_one_red_ring_neighbor
namespace BlueP132V1Assembly
open scoped Classical

noncomputable def redIncident (A : Finset Plane) (D : ℝ) : Finset Plane :=
  A.filter (fun p => ∃ q ∈ A, dist p q = D)

/-- The shell center cannot have a diameter edge. -/
theorem Geometry.center_red_isolated
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b) :
    z ∈ A \ redIncident A D := by
  refine Finset.mem_sdiff.mpr ⟨G.z_mem,?_⟩
  intro hz
  obtain ⟨_,q,hq,h⟩ := Finset.mem_filter.mp hz
  have hqz := G.no_escape q hq
  rw [dist_comm q z,h] at hqz
  exact (not_le_of_gt (G.third_lt.trans G.blue_lt)) hqz

private theorem no_red_incident_le_blue
    {A : Finset Plane} {D s t : ℝ} {z a b p r : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A \ redIncident A D) (hr : r ∈ A) :
    dist p r ≤ s := by
  obtain ⟨hp,hpr⟩ := Finset.mem_sdiff.mp hp
  by_cases he : p = r
  · subst r
    simpa using (positive_radius G.blue_mem).le
  · apply G.non_diameter_dist_le_blue hp hr he
    intro hh
    exact hpr (Finset.mem_filter.mpr ⟨hp,r,hr,hh⟩)

/-- The actual outside part H = A \ T in the odd-ring branch contains no blue
    edge, under precisely the point-set hypotheses of the frozen theorem. -/
theorem Geometry.odd_ring_red_isolated_no_blue
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hodd : HasOddRedCycle A D)
    (hp : p ∈ A \ redIncident A D) (hq : q ∈ A \ redIncident A D) :
    dist p q < s := by
  obtain ⟨n,hn,hodd,v,_,hmem,hred⟩ := hodd
  exact no_long_pair_outside_odd_ring (positive_radius G.blue_mem) G.blue_lt
    (by omega) hodd v hred (fun i => no_red_incident_le_blue G hp (hmem i))
    (fun i => no_red_incident_le_blue G hq (hmem i))

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.center_red_isolated
#print axioms BlueP132V1Assembly.Geometry.odd_ring_red_isolated_no_blue

-- P132 B, odd-ring short steps from allowed comparing edges.
-- Intended for concatenation after import Lean.Elab.Tactic.Omega.
namespace BlueP132RingSteps

/-- The edge in position i has endpoints in positions i and i+1 of an
    arc of length len. A ring endpoint must exclude itself and its adjacent
    ring vertex (guard 2); a pendant excludes just its parent (guard 1). -/
def AllowedInArc (leftGuard rightGuard len i : ℕ) : Prop :=
  leftGuard ≤ i ∧ i+1+rightGuard ≤ len

theorem allowed_iff (l r len : ℕ) :
    (∃ i, AllowedInArc l r len i) ↔ l+1+r ≤ len := by
  constructor
  · rintro ⟨i,hi,hj⟩
    omega
  · intro h
    exact ⟨l,le_rfl,h⟩

/-- When a sufficiently long arc supplies an allowed comparing edge, use
    the leftmost available edge (position l). No search or finite window. -/
theorem uncut_from_edges (l r len other p : ℕ)
    (h : ∀ i, AllowedInArc l r len i → other % 2 = p) :
    l+1+r ≤ len → other % 2 = p := by
  intro ht
  exact h l ⟨le_rfl,ht⟩

/-- Since the total cycle length is odd, the two arc lengths have opposite
    parity. If every long arc forces parity p on the complementary arc,
    a short arc of parity p always exists. -/
theorem short_arc_of_parity (a b k p : ℕ) (hp : p ≤ 1)
    (hOdd : (a+b) % 2 = 1)
    (ha : k ≤ a → b % 2 = p) (hb : k ≤ b → a % 2 = p) :
    (a<k ∧ a % 2 = p) ∨ (b<k ∧ b % 2 = p) := by
  by_cases hA : k ≤ a
  · have hBP := ha hA
    have hB : b<k := by
      by_contra hn
      have hAP := hb (by omega)
      omega
    exact Or.inr ⟨hB,hBP⟩
  · by_cases hB : k ≤ b
    · exact Or.inl ⟨by omega,hb hB⟩
    · have ho : a % 2 = p ∨ b % 2 = p := by omega
      rcases ho with h|h
      · exact Or.inl ⟨by omega,h⟩
      · exact Or.inr ⟨by omega,h⟩

/-- Two distinct ring vertices cannot be adjacent in a blue pair, so both
    arc lengths are at least two. In particular a triangle has no blue
    ring chord; in the pentagon the permitted directed step 3 is the
    reverse of step 2. -/
theorem ring_ring (a b : ℕ) (ha0 : 2 ≤ a) (hb0 : 2 ≤ b)
    (hOdd : (a+b) % 2 = 1)
    (ha : 5 ≤ a → b % 2 = 1) (hb : 5 ≤ b → a % 2 = 1) :
    a=3 ∨ b=3 := by
  have hs := short_arc_of_parity a b 5 1 (by decide) hOdd ha hb
  omega

/-- Ring versus pendant. Only coincidence with the parent is excluded;
    in the triangle a possibly adjacent ring vertex is captured by the
    directed step 2 in the other direction. -/
theorem ring_pendant (a b : ℕ) (ha0 : 0<a) (hb0 : 0<b)
    (hOdd : (a+b) % 2 = 1)
    (ha : 4 ≤ a → b % 2 = 0) (hb : 4 ≤ b → a % 2 = 0) :
    a=2 ∨ b=2 := by
  have hs := short_arc_of_parity a b 4 0 (by decide) hOdd ha hb
  omega

/-- Two pendants with different parents. Coincident parents are handled
    separately by comparing across an edge not incident to that parent. -/
theorem pendant_pendant (a b : ℕ) (ha0 : 0<a) (hb0 : 0<b)
    (hOdd : (a+b) % 2 = 1)
    (ha : 3 ≤ a → b % 2 = 1) (hb : 3 ≤ b → a % 2 = 1) :
    a=1 ∨ b=1 := by
  have hs := short_arc_of_parity a b 3 1 (by decide) hOdd ha hb
  omega

theorem ring_ring_of_comparisons (a b : ℕ) (ha0 : 2 ≤ a) (hb0 : 2 ≤ b)
    (hOdd : (a+b) % 2 = 1)
    (ha : ∀ i, AllowedInArc 2 2 a i → b % 2 = 1)
    (hb : ∀ i, AllowedInArc 2 2 b i → a % 2 = 1) :
    a=3 ∨ b=3 :=
  ring_ring a b ha0 hb0 hOdd
    (uncut_from_edges 2 2 a b 1 ha) (uncut_from_edges 2 2 b a 1 hb)

theorem ring_pendant_of_comparisons (a b : ℕ) (ha0 : 0<a) (hb0 : 0<b)
    (hOdd : (a+b) % 2 = 1)
    (ha : ∀ i, AllowedInArc 2 1 a i → b % 2 = 0)
    (hb : ∀ i, AllowedInArc 1 2 b i → a % 2 = 0) :
    a=2 ∨ b=2 :=
  ring_pendant a b ha0 hb0 hOdd
    (uncut_from_edges 2 1 a b 0 ha) (uncut_from_edges 1 2 b a 0 hb)

theorem pendant_pendant_of_comparisons (a b : ℕ) (ha0 : 0<a) (hb0 : 0<b)
    (hOdd : (a+b) % 2 = 1)
    (ha : ∀ i, AllowedInArc 1 1 a i → b % 2 = 1)
    (hb : ∀ i, AllowedInArc 1 1 b i → a % 2 = 1) :
    a=1 ∨ b=1 :=
  pendant_pendant a b ha0 hb0 hOdd
    (uncut_from_edges 1 1 a b 1 ha) (uncut_from_edges 1 1 b a 1 hb)

/-- If one blue exterior point contacts two ring vertices, both ring signs
    against a permitted comparison are equal (each is opposite the exterior
    point). Thus its even-directed separation is 2 or 4. -/
theorem ring_double_contact_of_comparisons (a b : ℕ) (ha0 : 0<a) (hb0 : 0<b)
    (hOdd : (a+b) % 2 = 1)
    (ha : ∀ i, AllowedInArc 2 2 a i → b % 2 = 0)
    (hb : ∀ i, AllowedInArc 2 2 b i → a % 2 = 0) :
    a=2 ∨ a=4 ∨ b=2 ∨ b=4 := by
  have hs := short_arc_of_parity a b 5 0 (by decide) hOdd
    (uncut_from_edges 2 2 a b 0 ha) (uncut_from_edges 2 2 b a 0 hb)
  omega

/-- Unambiguous bookkeeping for the three small rings. -/
theorem ring_ring_small (a b : ℕ) (ha0 : 2 ≤ a) (hb0 : 2 ≤ b)
    (hOdd : (a+b) % 2=1) (hSmall : a+b≤7) (hStep : a=3 ∨ b=3) :
    (a+b=5 ∧ ((a=2 ∧ b=3) ∨ (a=3 ∧ b=2))) ∨
    (a+b=7 ∧ ((a=3 ∧ b=4) ∨ (a=4 ∧ b=3))) := by
  omega

theorem ring_pendant_triangle (a b : ℕ) (ha : 0<a) (hb : 0<b) (h : a+b=3) :
    (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by
  omega

/-- One Boolean phase reversal corresponds to replacing a ring endpoint
    with its pendant. A geometry lemma need only supply alternating sign
    (turn each odd step) along the uncut arc, not a parity formula again. -/
def flip (x byFlip : Bool) : Bool := if byFlip then !x else x

theorem opposite_sign_iff (n : ℕ) (initial l r : Bool) :
    flip initial l ≠ flip (flip initial (decide (n % 2=1))) r ↔
    n % 2 = (if l=r then 1 else 0) := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with h|h <;>
    cases initial <;> cases l <;> cases r <;> simp [flip,h]

theorem same_sign_iff (n : ℕ) (initial l r : Bool) :
    flip initial l = flip (flip initial (decide (n % 2=1))) r ↔
    n % 2 = (if l=r then 0 else 1) := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with h|h <;>
    cases initial <;> cases l <;> cases r <;> simp [flip,h]

end BlueP132RingSteps

#print axioms BlueP132RingSteps.ring_ring_of_comparisons
#print axioms BlueP132RingSteps.ring_pendant_of_comparisons
#print axioms BlueP132RingSteps.pendant_pendant_of_comparisons
#print axioms BlueP132RingSteps.ring_double_contact_of_comparisons
/- Odd red circle has no nonconsecutive red chord. Offline Lean draft.
   Append after the checked exterior/even-arc rotation file in the same
   Lean source (uses its private fnext_val_cases). -/
namespace BlueP132V1Assembly
open scoped Classical

theorem ringRotate_one {n : ℕ} (a d : Fin n) (hd : d.val=1) :
    ringRotate a d = fnext a := by
  have ha := a.isLt
  apply Fin.ext
  rw [ringRotate_val,fnext_val_cases,hd]
  by_cases h : a.val+1<n
  · simp only [if_pos h]
  · simp only [if_neg h]
    omega

/-- Reverse direction by traversing the complementary number of
    steps, starting at the old arc's endpoint. -/
theorem ringRotate_complement {n : ℕ} (a d : Fin n) (hpos : 0<d.val) :
    ringRotate (ringRotate a d) (⟨n-d.val,by have hd:=d.isLt; omega⟩ : Fin n) = a := by
  have ha := a.isLt
  have hd := d.isLt
  apply Fin.ext
  rw [ringRotate_val]
  change (if (ringRotate a d).val+(n-d.val)<n then
    (ringRotate a d).val+(n-d.val) else (ringRotate a d).val+(n-d.val)-n) = a.val
  simp only [ringRotate_val]
  by_cases h0 : a.val+d.val<n
  · have h1 : ¬a.val+d.val+(n-d.val)<n := by omega
    simp only [if_pos h0,if_neg h1]
    omega
  · have h1 : a.val+d.val-n+(n-d.val)<n := by omega
    simp only [if_neg h0,if_pos h1]
    omega

/-- The d+1 arc vertices are distinct; an odd-length arc of d≥3
    ring edges closed by one red chord would be a simple even cycle. -/
theorem odd_arc_red_chord_impossible
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    {n : ℕ} (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (a d : Fin n) (hd3 : 3≤d.val) (hdOdd : d.val%2=1)
    (hclose : dist (v (ringRotate a d)) (v a)=D) : False := by
  have hd := d.isLt
  let embed (k : Fin (d.val+1)) : Fin n := ⟨k.val,by have hk:=k.isLt; omega⟩
  let w (k : Fin (d.val+1)) : Plane := v (ringRotate a (embed k))
  have hwInj : Function.Injective w := by
    intro k l h
    change v (ringRotate a (embed k)) = v (ringRotate a (embed l)) at h
    have hh := ringRotate_injective a (hinj h)
    exact Fin.ext (congrArg (fun i : Fin n => i.val) hh)
  have hwIn (k : Fin (d.val+1)) : w k ∈ A := hmem _
  have hwEdge (k : Fin (d.val+1)) : dist (w k) (w (fnext k))=D := by
    have hk := k.isLt
    change dist (v (ringRotate a (embed k)))
      (v (ringRotate a (embed (fnext k))))=D
    by_cases hInt : k.val<d.val
    · have hNext : (fnext k).val=k.val+1 := by
        rw [fnext_val_cases,if_pos (by omega : k.val+1<d.val+1)]
      have he : (embed (fnext k)).val=(embed k).val+1 := hNext
      rw [ringRotate_step a (embed k) (embed (fnext k)) he]
      exact hred _
    · have hLast : embed k=d := Fin.ext (by change k.val=d.val; omega)
      have hNext : (fnext k).val=0 := by
        rw [fnext_val_cases,if_neg (by omega : ¬k.val+1<d.val+1)]
      have hZero : (embed (fnext k)).val=0 := hNext
      rw [hLast,ringRotate_zero a _ hZero]
      exact hclose
  exact no_even_red_cycle A D hdiam (d.val+1) (by omega) (by omega) w hwInj hwIn hwEdge

/-- A red edge between distinct vertices of a red odd cycle
    necessarily joins cyclic neighbors; any other chord closes an
    even simple cycle along its odd arc. -/
theorem odd_red_ring_chord_is_neighbor
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    {n : ℕ} (hn : Odd n) (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (i j : Fin n) (hne : i≠j) (hr : dist (v i) (v j)=D) :
    fnext i=j ∨ fnext j=i := by
  by_contra no
  obtain ⟨a,b,d,H,Hpos,Heven,Hend⟩ := choose_even_ring_arc hn i j hne
  have hd := d.isLt
  have hE : n-d.val<n := by omega
  let e : Fin n := ⟨n-d.val,hE⟩
  have hArc : ringRotate b e=a := by
    rw [←Hend]
    exact ringRotate_complement a d Hpos
  have hnmod : n%2=1 := by
    obtain ⟨k,hk⟩ := hn
    omega
  have hOdd : e.val%2=1 := by change (n-d.val)%2=1; omega
  have h1 : e.val≠1 := by
    intro he
    have hc : fnext b=a := (ringRotate_one b e he).symm.trans hArc
    apply no
    rcases H with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inr (by simpa only [ha,hb] using hc)
    · exact Or.inl (by simpa only [ha,hb] using hc)
  have h3 : 3≤e.val := by omega
  have hclose : dist (v (ringRotate b e)) (v b)=D := by
    rw [hArc]
    rcases H with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]; exact hr
    · rw [ha,hb,dist_comm]; exact hr
  exact odd_arc_red_chord_impossible A D hdiam v hinj hmem hred b e h3 hOdd hclose

theorem odd_red_ring_red_iff_neighbor
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    {n : ℕ} (hn : Odd n) (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (i j : Fin n) (hne : i≠j) :
    dist (v i) (v j)=D ↔ fnext i=j ∨ fnext j=i := by
  constructor
  · exact odd_red_ring_chord_is_neighbor A D hdiam hn v hinj hmem hred i j hne
  · rintro (h | h)
    · simpa only [h] using hred i
    · rw [dist_comm]
      simpa only [h] using hred j

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.odd_red_ring_red_iff_neighbor
namespace BlueP132V1Assembly
open scoped Classical

theorem ring_vertex_red_incident
    {A : Finset Plane} {D : ℝ} {n : ℕ} (v : Fin n → Plane)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i))=D)
    (i : Fin n) : v i ∈ redIncident A D :=
  Finset.mem_filter.mpr ⟨hmem i, v (fnext i), hmem _, hred i⟩

/-- Every red-incident point off the odd ring is a pendant, with exactly
    one red neighbor on the ring and none outside it. -/
theorem Geometry.odd_ring_exterior_is_pendant
    {A : Finset Plane} {D s t : ℝ} {z a b x : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (v : Fin n → Plane) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ A) (hred : ∀ i, dist (v i) (v (fnext i)) = D)
    (hx : x ∈ redIncident A D) (hout : ∀ i, x ≠ v i) :
    ∃ i : Fin n, dist x (v i) = D ∧
      (∀ j : Fin n, dist x (v j) = D → j = i) ∧
      (∀ y ∈ A, dist x y = D → y = v i) := by
  obtain ⟨hx,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,hi⟩ := G.red_edge_meets_odd_ring hx hy hxy hn hodd v hmem hred
  have hyv : y = v i := ((hi.resolve_left (Ne.symm (hout i))).symm)
  have hxi : dist x (v i) = D := by simpa only [hyv] using hxy
  have uniq (j : Fin n) (hj : dist x (v j) = D) : j = i :=
    exterior_has_at_most_one_red_ring_neighbor A D (fun _ hp _ hq => G.pair_dist_le_diameter hp hq)
      hodd v hinj hmem hred x hx hout j i hj hxi
  refine ⟨i,hxi,uniq,?_⟩
  intro w hw hxw
  obtain ⟨j,hj⟩ := G.red_edge_meets_odd_ring hx hw hxw hn hodd v hmem hred
  have hwv : w = v j := ((hj.resolve_left (Ne.symm (hout j))).symm)
  have hj' : dist x (v j) = D := by simpa only [hwv] using hxw
  exact hwv.trans (congrArg v (uniq j hj'))

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.odd_ring_exterior_is_pendant
/- P132 ordinary b-neighbor: endpoints and interpolation ONLY.
   Append after checked BlueP132ArcKernel in the same Lean file, retaining
   earlier private sq_mono/sq_strict. Hoist FieldSimp/Sqrt imports as needed.
   Existing ordinary scalar draft's two endpoint lemmas are copied verbatim.
   New bracketing and interpolation wrapper are OFFLINE, not compiled. -/
namespace BlueP132ArcKernel

/-- The central-origin shell endpoint of an ordinary b-contact, with all
operations algebraic in the 60-degree-free coordinates (c,u). -/
theorem ordinary_right_shell_corner
    {t h L k s c u : ℝ} (g : AnchorHyp t h L k)
    (hs : t < s) (hsD : s < 2*L)
    (hc : 0 < c) (hc2 : c < 1/2) (hu : 0 ≤ u)
    (hunit : c^2+u^2=1) (hcord : 2*t^2*(1-c)=s^2) :
    let X := c*h+u*L
    let Y := -c*L+u*h
    h < X ∧ 0 < Y ∧ Y < L ∧
    sqNorm X Y=t^2 ∧ sqDist h (-L) X Y=s^2 := by
  dsimp only
  have hs0 : 0 < s := lt_trans g.ht hs
  have hh0 := lt_of_lt_of_le g.hL g.hh
  have hc1 : c < 1 := by linarith
  have hcSq : c^2 < (1/2 : ℝ)^2 := sq_strict hc.le hc2
  have huC : c < u := by
    by_contra! h
    have he := sq_mono hu h
    nlinarith
  have hsu : s^2 < (2*L)^2 := sq_strict hs0.le hsD
  have hgap : 0 < 2*L^2-(1-c)*t^2 := by nlinarith only [hsu,hcord]
  have hXsplit : (u*L)^2-((1-c)*h)^2 =
      (1-c)*(2*L^2-(1-c)*t^2) := by
    linear_combination L^2*hunit-(1-c)^2*g.hn
  have hYsplit : ((1+c)*L)^2-(u*h)^2 =
      (1+c)*(2*L^2-(1-c)*t^2) := by
    linear_combination (c^2-1)*g.hn-h^2*hunit
  have hXSq : ((1-c)*h)^2 < (u*L)^2 := by
    nlinarith only [hXsplit,mul_pos (sub_pos.mpr hc1) hgap]
  have hYSq : (u*h)^2 < ((1+c)*L)^2 := by
    nlinarith only [hYsplit,mul_pos (show 0 < 1+c by linarith) hgap]
  have hXoff : (1-c)*h < u*L := by
    by_contra! h
    exact (not_lt_of_ge (sq_mono (mul_nonneg hu g.hL.le) h)) hXSq
  have hYoff : u*h < (1+c)*L := by
    by_contra! h
    have he : 0 ≤ (1+c)*L := mul_nonneg (by linarith) g.hL.le
    exact (not_lt_of_ge (sq_mono he h)) hYSq
  have hYmid : c*L < u*h :=
    (mul_lt_mul_of_pos_right huC g.hL).trans_le (mul_le_mul_of_nonneg_left g.hh hu)
  have hN : sqNorm (c*h+u*L) (-c*L+u*h)=t^2 := by
    unfold sqNorm
    linear_combination (h^2+L^2)*hunit+g.hn
  have hRing : sqDist h (-L) (c*h+u*L) (-c*L+u*h) =
      ((1-c)^2+u^2)*(h^2+L^2) := by
    unfold sqDist
    ring
  rw [g.hn] at hRing
  have hB : sqDist h (-L) (c*h+u*L) (-c*L+u*h)=s^2 := by
    linear_combination hRing+t^2*hunit+hcord
  exact ⟨by linarith,by linarith,by linarith,hN,hB⟩

/-- The ordinary left endpoint of the b-s-circle is in or strictly within
the z disk, without any angular comparison. -/
theorem ordinary_left_corner
    {t h L k s m Z : ℝ} (g : AnchorHyp t h L k)
    (hs : 0 < s) (hsD : s < 2*L)
    (hm : 0 ≤ m) (hZ : 0 ≤ Z)
    (hc : m^2+Z^2=s^2) (hH : 4*L*(Z-L)=s^2-t^2) :
    sqNorm (h-m) (Z-L) < t^2 ∧
    sqDist h (-L) (h-m) (Z-L)=s^2 ∧
    sqDist h L (h-m) (Z-L)=t^2 := by
  have hsum : s ≤ m+Z := by
    by_contra! h
    have he := sq_strict (show 0 ≤ m+Z by linarith) h
    nlinarith only [he,hc,mul_nonneg hm hZ]
  have hmZ : L*s ≤ h*m+L*Z := by
    nlinarith only [mul_le_mul_of_nonneg_left hsum g.hL.le,
      mul_nonneg (sub_nonneg.mpr g.hh) hm]
  have hf : sqNorm (h-m) (Z-L) = t^2+s^2-2*(h*m+L*Z) := by
    unfold sqNorm
    linear_combination g.hn+hc
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hf,hmZ,mul_pos hs (sub_pos.mpr hsD)]
  · unfold sqDist
    linear_combination hc
  · unfold sqDist
    linear_combination hc-hH

/-- Data needed by the same-half-circle endpoint theorem, with the
    corner facts kept for the next point-to-lens argument. -/
structure OrdinaryBBracket (t h L s px py : ℝ) where
  xl : ℝ
  yl : ℝ
  xr : ℝ
  yr : ℝ
  left_x : xl ≤ h
  left_y : 0 < yl
  right_x : h < xr
  right_y : 0 < yr
  right_y_lt : yr < L
  left_a : sqDist h L xl yl=t^2
  left_b : sqDist h (-L) xl yl=s^2
  left_z : sqNorm xl yl<t^2
  right_b : sqDist h (-L) xr yr=s^2
  right_z : sqNorm xr yr=t^2
  px_left : xl ≤ px
  px_right : px ≤ xr
  py_left : yl ≤ py

noncomputable def ordinary_b_bracket
    {t h L k s x y : ℝ} (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hpB : sqDist h (-L) x y=s^2) (hpA : sqDist h L x y≤t^2)
    (hpZ : sqNorm x y≤t^2) : OrdinaryBBracket t h L s x y := by
  have hs0 : 0<s := g.ht.trans hs
  have hh0 : 0<h := g.hL.trans_le g.hh
  have hL4 : 0<4*L := by linarith only [g.hL]
  have htS := sq_strict g.ht.le hs
  have hs2D := sq_strict hs0.le hsD
  let r : ℝ := (s^2-t^2)/(4*L)
  let Z : ℝ := r+L
  have hr : 0<r := div_pos (sub_pos.mpr htS) hL4
  have hZ : 0≤Z := by dsimp only [Z]; linarith only [hr,g.hL]
  have hR : 4*L*r=s^2-t^2 := by
    dsimp only [r]
    field_simp [ne_of_gt hL4,g.hL.ne'] <;> ring
  have hpB' : (x-h)^2+(y+L)^2=s^2 := by
    unfold sqDist at hpB
    nlinarith only [hpB]
  have hpA' : (x-h)^2+(y-L)^2≤t^2 := by
    unfold sqDist at hpA
    nlinarith only [hpA]
  have hy : r≤y := by
    by_contra! h
    nlinarith only [hpA',hpB',hR,mul_pos hL4 (sub_pos.mpr h)]
  have hZy : Z≤y+L := by dsimp only [Z]; linarith only [hy]
  have hZ2 := sq_mono hZ hZy
  have hrad : 0≤s^2-Z^2 := by nlinarith only [hZ2,hpB',sq_nonneg (x-h)]
  let m : ℝ := Real.sqrt (s^2-Z^2)
  have hm : 0≤m := Real.sqrt_nonneg _
  have hmsq : m^2+Z^2=s^2 := by
    have he : m^2=s^2-Z^2 := Real.sq_sqrt hrad
    linarith only [he]
  have hZR : 4*L*(Z-L)=s^2-t^2 := by
    dsimp only [Z]
    nlinarith only [hR]
  let xl : ℝ := h-m
  let yl : ℝ := Z-L
  have hLeft : sqNorm xl yl<t^2 ∧
      sqDist h (-L) xl yl=s^2 ∧ sqDist h L xl yl=t^2 :=
    ordinary_left_corner g hs0 hsD hm hZ hmsq hZR
  have hSyl : yl=r := by dsimp only [yl,Z]; ring
  have hxl : xl≤x := by
    by_contra! hbad
    have hSq := sq_strict hm (show m<h-x by dsimp only [xl] at hbad; linarith only [hbad])
    nlinarith only [hpB',hZ2,hmsq,hSq]
  have h4L : 4*L^2≤2*t^2 := by
    have he := sq_mono g.hL.le g.hh
    nlinarith only [g.hn,he]
  have hs2t : s^2<2*t^2 := by nlinarith only [hs2D,h4L]
  have hden : 0<2*t^2 := mul_pos (by norm_num) (pow_pos g.ht 2)
  let c : ℝ := (2*t^2-s^2)/(2*t^2)
  have hc : 0<c := div_pos (sub_pos.mpr hs2t) hden
  have hc2 : c<(1/2 : ℝ) := by
    dsimp only [c]
    exact (div_lt_iff₀ hden).2 (by nlinarith only [htS])
  have hcSq := sq_strict hc.le hc2
  have hradR : 0≤1-c^2 := by nlinarith only [hcSq]
  let u : ℝ := Real.sqrt (1-c^2)
  have hu : 0≤u := Real.sqrt_nonneg _
  have hunit : c^2+u^2=1 := by
    have he : u^2=1-c^2 := Real.sq_sqrt hradR
    linarith only [he]
  have hcord : 2*t^2*(1-c)=s^2 := by
    dsimp only [c]
    field_simp [ne_of_gt hden,g.ht.ne'] <;> ring
  let xr : ℝ := c*h+u*L
  let yr : ℝ := -c*L+u*h
  have hRight : h<xr ∧ 0<yr ∧ yr<L ∧ sqNorm xr yr=t^2 ∧
      sqDist h (-L) xr yr=s^2 :=
    ordinary_right_shell_corner g hs hsD hc hc2 hu hunit hcord
  have hLineP : h*(x-h)-L*(y+L)≤-s^2/2 := by
    unfold sqNorm at hpZ
    nlinarith only [hpZ,hpB',g.hn]
  have hBR : (xr-h)^2+(yr+L)^2=s^2 := by
    have hh := hRight.2.2.2.2
    unfold sqDist at hh
    nlinarith only [hh]
  have hLineR : h*(xr-h)-L*(yr+L)=-s^2/2 := by
    have hh := hRight.2.2.2.1
    unfold sqNorm at hh
    nlinarith only [hh,hBR,g.hn]
  have hxr : x≤xr := by
    by_contra! hbad
    have hSq := sq_strict (sub_nonneg.mpr hRight.1.le)
      (show xr-h<x-h by linarith only [hbad])
    have hyR : y+L<yr+L := by
      by_contra! hY
      have he := sq_mono (show 0≤yr+L by linarith only [hRight.2.1,g.hL]) hY
      nlinarith only [hpB',hBR,hSq,he]
    have hhx := mul_pos hh0 (sub_pos.mpr hbad)
    have hhy := mul_pos g.hL (sub_pos.mpr hyR)
    nlinarith only [hLineP,hLineR,hhx,hhy]
  exact ⟨xl,yl,xr,yr,by dsimp only [xl]; linarith only [hm],
    by rw [hSyl]; exact hr,hRight.1,hRight.2.1,hRight.2.2.1,
    hLeft.2.2,hLeft.2.1,hLeft.1,hRight.2.2.2.2,hRight.2.2.2.1,
    hxl,hxr,by rw [hSyl]; exact hy⟩

/-- The first-stage usable interface. For any target on the upper
    half-plane relative to b, a bound valid at the two endpoints
    automatically holds at the given ordinary point x,y. -/
theorem OrdinaryBBracket.endpoint_dist_bound
    {t h L s x y qx qy M : ℝ} (C : OrdinaryBBracket t h L s x y)
    (hL : 0<L) (hpB : sqDist h (-L) x y=s^2) (hq : 0≤qy+L)
    (hl : sqDist qx qy C.xl C.yl≤M) (hr : sqDist qx qy C.xr C.yr≤M) :
    sqDist qx qy x y≤M := by
  let d := C.xr-C.xl
  have hd : 0<d := sub_pos.mpr (C.left_x.trans_lt C.right_x)
  let A := (C.xr-x)/d
  let B := (x-C.xl)/d
  have hA : 0≤A := div_nonneg (sub_nonneg.mpr C.px_right) hd.le
  have hB : 0≤B := div_nonneg (sub_nonneg.mpr C.px_left) hd.le
  have hAB : A+B=1 := by
    dsimp only [A,B]
    field_simp [ne_of_gt hd] <;> dsimp only [d] <;> ring
  have hX : x-h=A*(C.xl-h)+B*(C.xr-h) := by
    dsimp only [A,B]
    field_simp [ne_of_gt hd] <;> dsimp only [d] <;> ring
  have circle (a b : ℝ) : sqNorm (a-h) (b+L)=sqDist h (-L) a b := by
    unfold sqNorm sqDist
    ring
  have shift (a b : ℝ) : sqDist (qx-h) (qy+L) (a-h) (b+L)=sqDist qx qy a b := by
    unfold sqDist
    ring
  have hU : sqNorm (C.xl-h) (C.yl+L)=s^2 := (circle _ _).trans C.left_b
  have hV : sqNorm (C.xr-h) (C.yr+L)=s^2 := (circle _ _).trans C.right_b
  have hW : sqNorm (x-h) (y+L)=s^2 := (circle _ _).trans hpB
  have hUL : 0≤C.yl+L := by linarith only [C.left_y,hL]
  have hVL : 0≤C.yr+L := by linarith only [C.right_y,hL]
  have hWL : 0≤y+L := by linarith only [C.left_y,C.py_left,hL]
  have H := same_half_circle_dist_endpoint_bound s M
    (C.xl-h) (C.yl+L) (C.xr-h) (C.yr+L) (x-h) (y+L) (qx-h) (qy+L) A B
    hA hB hAB hU hV hW hX hUL hVL hWL hq
    (by rwa [shift]) (by rwa [shift])
  rwa [shift] at H

end BlueP132ArcKernel
namespace BlueP132V1Assembly

theorem Geometry.outside_anchor_distance_class
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A)
    (hpa : dist p a ≠ D) (hpb : dist p b ≠ D)
    (hpc : ¬ (dist p a = s ∧ dist p b = s)) :
    (dist p a ≤ t ∧ dist p b ≤ t) ∨
      (dist p a = s ∧ dist p b ≤ t) ∨ (dist p a ≤ t ∧ dist p b = s) := by
  have hs := positive_radius G.blue_mem
  have short_or_blue (q : Plane) (hq : q ∈ A) (h : dist p q ≠ D) :
      dist p q ≤ t ∨ dist p q = s := by
    by_cases he : p = q
    · subst q
      exact Or.inl (by simpa using (positive_radius G.third_mem).le)
    · have hle := G.non_diameter_dist_le_blue hp hq he h
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (G.sub_blue_dist_le_third hp hq hlt)
      · exact Or.inr heq
  rcases short_or_blue a G.a_mem hpa with h | h <;>
    rcases short_or_blue b G.b_mem hpb with h' | h'
  · exact Or.inl ⟨h,h'⟩
  · exact Or.inr (Or.inr ⟨h,h'⟩)
  · exact Or.inr (Or.inl ⟨h,h'⟩)
  · exact (hpc ⟨h,h'⟩).elim

end BlueP132V1Assembly

namespace BlueP132BFrame
open BlueP132ArcKernel (sqDist sqNorm)

theorem AnchorFrame.normalized_shell_distances
    {z a b p : Plane} {D t : ℝ} (F : AnchorFrame z a b D t) :
    sqNorm (lensX F p) (lensY F p) = dist p z ^ 2 ∧
    sqDist F.h (D/2) (lensX F p) (lensY F p) = dist p a ^ 2 ∧
    sqDist F.h (-(D/2)) (lensX F p) (lensY F p) = dist p b ^ 2 := by
  obtain ⟨hzX,hzY⟩ := lens_center_z F
  obtain ⟨haX,haY⟩ := lens_center_a F
  obtain ⟨hbX,hbY⟩ := lens_center_b F
  constructor
  · simpa only [Sq,sqNorm,hzX,hzY,sub_zero] using lens_metric F p z
  · constructor
    · simpa only [Sq,sqDist,haX,haY,dist_comm a p] using lens_metric F a p
    · simpa only [Sq,sqDist,hbX,hbY,dist_comm b p] using lens_metric F b p

end BlueP132BFrame

#print axioms BlueP132V1Assembly.Geometry.outside_anchor_distance_class
#print axioms BlueP132BFrame.AnchorFrame.normalized_shell_distances

#print axioms BlueP132ArcKernel.ordinary_b_bracket
#print axioms BlueP132ArcKernel.OrdinaryBBracket.endpoint_dist_bound
namespace BlueP132V1Assembly
open scoped Classical

noncomputable def commonBlue (A : Finset Plane) (s : ℝ) (a b : Plane) : Finset Plane :=
  A.filter (fun p => dist p a = s ∧ dist p b = s)

noncomputable def anchorCore (A : Finset Plane) (D s : ℝ) (a b : Plane) : Finset Plane :=
  (({a,b} ∪ redFan A D a b) ∪ redFan A D b a) ∪ commonBlue A s a b

theorem Geometry.anchorCore_subset
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : anchorCore A D s a b ⊆ A := by
  intro p hp
  simp only [anchorCore,commonBlue,redFan,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_filter] at hp
  rcases hp with (((h | h) | h) | h) | h
  · simpa only [h] using G.a_mem
  · simpa only [h] using G.b_mem
  · exact h.1
  · exact h.1
  · exact h.1

theorem Geometry.center_outside_anchorCore
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : z ∈ A \ anchorCore A D s a b := by
  refine Finset.mem_sdiff.mpr ⟨G.z_mem,?_⟩
  intro hz
  simp only [anchorCore, commonBlue, redFan, Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_filter,dist_comm a z,dist_comm b z,G.za,G.zb] at hz
  have ht := positive_radius G.third_mem
  have hnA : z ≠ a := dist_pos.mp (by rw [G.za]; exact ht)
  have hnB : z ≠ b := dist_pos.mp (by rw [G.zb]; exact ht)
  rcases hz with (((h | h) | h) | h) | h
  · exact hnA h
  · exact hnB h
  · exact (ne_of_lt (G.third_lt.trans G.blue_lt)) h.2.2
  · exact (ne_of_lt (G.third_lt.trans G.blue_lt)) h.2.2
  · exact (ne_of_lt G.third_lt) h.2.1

theorem Geometry.outside_anchorCore_class
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A \ anchorCore A D s a b) :
    (dist p a ≤ t ∧ dist p b ≤ t) ∨
      (dist p a = s ∧ dist p b ≤ t) ∨ (dist p a ≤ t ∧ dist p b = s) := by
  obtain ⟨hp,hnot⟩ := Finset.mem_sdiff.mp hp
  have hel : ¬ ((((p = a ∨ p = b) ∨ (p ∈ A ∧ p ≠ b ∧ dist a p = D)) ∨
      (p ∈ A ∧ p ≠ a ∧ dist b p = D)) ∨ (p ∈ A ∧ dist p a = s ∧ dist p b = s)) := by
    simpa only [anchorCore,commonBlue,redFan,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_filter] using hnot
  have hna : p ≠ a := fun h => hel (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hnb : p ≠ b := fun h => hel (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hpa : dist p a ≠ D := fun h => hel (Or.inl (Or.inl (Or.inr ⟨hp,hnb,(dist_comm a p).trans h⟩)))
  have hpb : dist p b ≠ D := fun h => hel (Or.inl (Or.inr ⟨hp,hna,(dist_comm b p).trans h⟩))
  exact G.outside_anchor_distance_class hp hpa hpb (fun h => hel (Or.inr ⟨hp,h⟩))

theorem Geometry.commonBlue_card_le_one
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : (commonBlue A s a b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,hpa,hpb⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hqa,hqb⟩ := Finset.mem_filter.mp hq
  exact G.common_blue_anchor_unique hp hq hpa hpb hqa hqb

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.anchorCore_subset
#print axioms BlueP132V1Assembly.Geometry.center_outside_anchorCore
#print axioms BlueP132V1Assembly.Geometry.outside_anchorCore_class
#print axioms BlueP132V1Assembly.Geometry.commonBlue_card_le_one
/- P132 ordinary-neighbor stage 2: b ordinary to the three-disc K.
   Append after checked ArcKernel and the ordinary bracket stage 1 in
   the same Lean file. No local or remote Lean was run for this draft. -/
namespace BlueP132ArcKernel

/-- On the common right shell, a point with py≥0 and px≥−py is
at least as far from the lower corner as from any lower shell point. -/
theorem shell_arc_leftish_endpoint
    (t X Y x R px py : ℝ)
    (h0 : 0 < X) (hXY : Y ≤ X)
    (hX : X ≤ x) (hR : 0 ≤ R) (hRY : R ≤ Y)
    (hQ : x^2+R^2=t^2) (hC : X^2+Y^2=t^2)
    (hpy : 0 ≤ py) (hpx : -py ≤ px) :
    sqDist px py x (-R) ≤ sqDist px py X (-Y) := by
  have hEq : (x-X)*(x+X)=(Y-R)*(Y+R) := by
    linear_combination hQ-hC
  have he : x-X ≤ Y-R := by
    by_contra! h
    have hpos : 0 < x+X := by linarith
    have hu := mul_lt_mul_of_pos_right h hpos
    have hd := mul_le_mul_of_nonneg_left (show Y+R ≤ x+X by linarith) (show 0 ≤ Y-R by linarith)
    linarith only [hEq,hu,hd]
  have hdot : 0 ≤ px*(x-X)+py*(Y-R) := by
    nlinarith only [mul_nonneg (show 0 ≤ px+py by linarith)
        (show 0 ≤ x-X by linarith),mul_nonneg hpy (show 0 ≤ Y-R-(x-X) by linarith)]
  unfold sqDist
  nlinarith only [hQ,hC,hdot]

private theorem ordinary_sqDist_swap (a b x y : ℝ) :
    sqDist a b x y=sqDist x y a b := by unfold sqDist; ring

/-- The right endpoint is no farther than the t radius from any
    common-lens point: choose the anchor opposite the ordinate of q. -/
theorem OrdinaryBBracket.right_dist_le_lens
    {t h L k s px py qx qy : ℝ} (g : AnchorHyp t h L k)
    (C : OrdinaryBBracket t h L s px py) (Hq : InLens t h L qx qy) :
    sqDist C.xr C.yr qx qy≤t^2 := by
  have hqx := (lens_pos_and_y g Hq).1
  have hn := C.right_z
  unfold sqNorm at hn
  have hh : 0≤(C.xr-h)*qx := mul_nonneg (sub_nonneg.mpr C.right_x.le) hqx
  by_cases hq : 0≤qy
  · have hb := Hq.2.2
    unfold sqDist at hb ⊢
    have hy : 0≤(C.yr+L)*qy :=
      mul_nonneg (by linarith only [C.right_y,g.hL]) hq
    nlinarith only [hb,hn,g.hn,hh,hy]
  · have ha := Hq.2.1
    unfold sqDist at ha ⊢
    have hy : 0≤(C.yr-L)*qy :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr C.right_y_lt.le) (le_of_not_ge hq)
    nlinarith only [ha,hn,g.hn,hh,hy]

private theorem OrdinaryBBracket.left_x_ge_neg_y
    {t h L k s px py : ℝ} (g : AnchorHyp t h L k)
    (C : OrdinaryBBracket t h L s px py) : -C.yl ≤ C.xl := by
  have hh : 0<h := g.hL.trans_le g.hh
  have hA := C.left_a
  unfold sqDist at hA
  have hdot : 0≤h*C.xl+L*C.yl := by
    nlinarith only [hA,g.hn,sq_nonneg C.xl,sq_nonneg C.yl]
  have hy := mul_nonneg (sub_nonneg.mpr g.hh) C.left_y.le
  by_contra! hn
  have hneg := mul_pos hh (sub_pos.mpr hn)
  nlinarith only [hneg,hdot,hy]

private theorem OrdinaryBBracket.left_y_le_anchor
    {t h L k s px py : ℝ} (g : AnchorHyp t h L k)
    (C : OrdinaryBBracket t h L s px py) (hs : 0<s) (hsD : s<2*L) :
    C.yl≤L := by
  have hB := C.left_b
  unfold sqDist at hB
  have hsQ := sq_strict hs.le hsD
  by_contra! hy
  have hm := sq_mono (show 0≤2*L by linarith only [g.hL])
    (show 2*L≤C.yl+L by linarith only [hy])
  nlinarith only [hB,hsQ,hm,sq_nonneg (h-C.xl)]

/-- Actual strict lower shell corner estimate, via dy=k*dx>dx and
    xl≥-yl. No assumption that P_L belongs to K. -/
theorem OrdinaryBBracket.left_lower_corner_strict
    {t h L k s px py : ℝ} (g : AnchorHyp t h L k)
    (C : OrdinaryBBracket t h L s px py) :
    sqDist C.xl C.yl ((h+k*L)/2) (-((k*h-L)/2)) < s^2 := by
  let X := (h+k*L)/2
  let Y := (k*h-L)/2
  obtain ⟨_,_,hhX,hn,_,_,_⟩ := corner_package g
  change h<X at hhX
  change X^2+Y^2=t^2 at hn
  have hdx : 0<X-h := sub_pos.mpr hhX
  have hdy : L-Y=k*(X-h) := by
    dsimp only [X,Y]
    linear_combination -(L/2)*g.hk2
  have hD : 0<(L-Y)-(X-h) := by
    nlinarith only [hdy,mul_pos (sub_pos.mpr g.hk) hdx]
  have h1 : 0≤C.xl+C.yl := by linarith only [C.left_x_ge_neg_y g]
  have hdot : 0<C.xl*(X-h)+C.yl*(L-Y) := by
    nlinarith only [mul_nonneg h1 hdx.le,mul_pos C.left_y hD]
  have hb := C.left_b
  change sqDist C.xl C.yl X (-Y) < s^2
  unfold sqDist at hb ⊢
  nlinarith only [hb,hn,g.hn,hdot]

/-- Lower cap reduction for P_L, which is not in the common lens.
    The old whole-lens endpoint theorem assumes its first point is in K;
    here the z-shell is handled by the no-trig leftish-shell lemma,
    while the a-circle arc still uses the already checked half-circle. -/
theorem OrdinaryBBracket.left_dist_lt_lens
    {t h L k s px py qx qy : ℝ} (g : AnchorHyp t h L k)
    (C : OrdinaryBBracket t h L s px py) (hs : t<s) (hsD : s<2*L)
    (Hq : InLens t h L qx qy) : sqDist C.xl C.yl qx qy<s^2 := by
  let X := (h+k*L)/2
  let Y := (k*h-L)/2
  have hpack : 0<X ∧ 0<Y ∧ h<X ∧ X^2+Y^2=t^2 ∧
      (X-h)^2+(Y+L)^2=t^2 ∧ 2*h*X-2*L*Y=t^2 ∧ (2*Y)^2<t^2 :=
    corner_package g
  obtain ⟨hX,hY,hhX,hn,ha,hdot,_⟩ := hpack
  have hh : 0<h := g.hL.trans_le g.hh
  have hLs : C.yl≤L := C.left_y_le_anchor g (g.ht.trans hs) hsD
  have hLow : sqDist C.xl C.yl X (-Y)<s^2 := C.left_lower_corner_strict g
  have hZ : sqDist C.xl C.yl 0 0 < s^2 := by
    have hhZ := C.left_z
    unfold sqNorm at hhZ
    unfold sqDist
    nlinarith only [hhZ,sq_strict g.ht.le hs]
  obtain ⟨R,hR,hl,hr,hK,hE⟩ := lower_cap g Hq
  have hx := (lens_pos_and_y g hK).1
  obtain ⟨hzq,haq,_⟩ := hK
  unfold sqNorm at hzq
  unfold sqDist at haq
  have hCap : sqDist C.xl C.yl qx (-R)<s^2 := by
    rcases hE with hOnZ | hOnA
    · have hRY : R≤Y := by
        by_contra! hbig
        have hRsq := sq_strict hY.le hbig
        have hxX : qx<X := by
          by_contra! hbad
          have hxsq := sq_mono hX.le hbad
          linarith only [hRsq,hxsq,hOnZ,hn]
        have hcap : t^2≤2*h*qx-2*L*R := by nlinarith only [haq,hOnZ,g.hn]
        have h₁ := mul_pos hh (sub_pos.mpr hxX)
        have h₂ := mul_pos g.hL (sub_pos.mpr hbig)
        nlinarith only [hcap,hdot,h₁,h₂]
      have hxX : X≤qx := by
        by_contra! hbad
        have hxsq := sq_strict hx hbad
        have hysq := sq_mono hR hRY
        linarith only [hxsq,hysq,hOnZ,hn]
      have hH : h<k*L := by dsimp only [X] at hhX; linarith only [hhX]
      have hK1 : 0<k-1 := sub_pos.mpr g.hk
      have ha1 := mul_pos hK1 (sub_pos.mpr hH)
      have ha2 := mul_pos hK1 g.hL
      have ha3 : (k^2-3)*L=0 := by linear_combination L*g.hk2
      have hYX : Y≤X := by dsimp only [X,Y]; nlinarith only [ha1,ha2,ha3]
      exact (shell_arc_leftish_endpoint t X Y qx R C.xl C.yl
        hX hYX hxX hR hRY hOnZ hn C.left_y.le (C.left_x_ge_neg_y g)).trans_lt hLow
    · have hxX : qx≤X := by
        by_contra! hbig
        have hXs := sq_strict (show 0≤X-h by linarith only [hhX])
          (show X-h<qx-h by linarith only [hbig])
        have hRY : R<Y := by
          by_contra! hh
          have hYs := sq_mono (show 0≤Y+L by linarith only [hY,g.hL])
            (show Y+L≤R+L by linarith only [hh])
          linarith only [hOnA,ha,hXs,hYs]
        have hcap : 2*h*qx-2*L*R≤t^2 := by nlinarith only [hOnA,hzq,g.hn]
        have h₁ := mul_pos hh (sub_pos.mpr hbig)
        have h₂ := mul_pos g.hL (sub_pos.mpr hRY)
        nlinarith only [hcap,hdot,h₁,h₂]
      let B := qx/X
      let A := 1-B
      have hB : 0≤B := div_nonneg hx hX.le
      have hB1 : B≤1 := (div_le_iff₀ hX).mpr (by linarith only [hxX])
      have hA : 0≤A := sub_nonneg.mpr hB1
      have hAB : A+B=1 := by dsimp only [A]; ring
      have hmul : B*X=qx := div_mul_cancel₀ _ hX.ne'
      have hW : qx-h=A*(-h)+B*(X-h) := by dsimp only [A]; linear_combination -hmul
      let M := max (sqDist C.xl C.yl 0 0) (sqDist C.xl C.yl X (-Y))
      have hM : M<s^2 := (max_lt_iff).mpr ⟨hZ,hLow⟩
      have he0 : sqDist C.xl C.yl 0 0≤M := le_max_left _ _
      have heL : sqDist C.xl C.yl X (-Y)≤M := le_max_right _ _
      have hf := same_half_circle_dist_endpoint_bound t M
        (-h) L (X-h) (Y+L) (qx-h) (R+L) (C.xl-h) (L-C.yl) A B hA hB hAB
        (by unfold sqNorm; linear_combination g.hn)
        ha hOnA hW g.hL.le
        (by linarith only [hY,g.hL]) (by linarith only [hR,g.hL]) (sub_nonneg.mpr hLs)
        (by unfold sqDist at he0 ⊢; nlinarith only [he0])
        (by unfold sqDist at heL ⊢; nlinarith only [heL])
      have hsqr : sqDist C.xl C.yl qx (-R)≤M := by
        unfold sqDist at hf ⊢
        nlinarith only [hf]
      exact hsqr.trans_lt hM
  have hm := mul_nonneg (show 0≤R+qy by linarith only [hl])
    (show 0≤2*C.yl+R-qy by linarith only [C.left_y,hr])
  unfold sqDist at hCap ⊢
  nlinarith only [hCap,hm]

theorem ordinary_b_dist_lt_lens
    {t h L k s px py qx qy : ℝ} (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hpB : sqDist h (-L) px py=s^2) (hpA : sqDist h L px py≤t^2)
    (hpZ : sqNorm px py≤t^2) (Hq : InLens t h L qx qy) :
    sqDist px py qx qy<s^2 := by
  let C := ordinary_b_bracket g hs hsD hpB hpA hpZ
  have hl := C.left_dist_lt_lens g hs hsD Hq
  have hr := C.right_dist_le_lens g Hq
  rw [ordinary_sqDist_swap C.xl C.yl qx qy] at hl
  rw [ordinary_sqDist_swap C.xr C.yr qx qy] at hr
  let M := max (sqDist qx qy C.xl C.yl) (t^2)
  have hLL : sqDist qx qy C.xl C.yl≤M := by
    dsimp only [M]
    exact le_max_left (sqDist qx qy C.xl C.yl) (t^2)
  have hRR : sqDist qx qy C.xr C.yr≤M := by
    exact hr.trans (show t^2 ≤ M from le_max_right (sqDist qx qy C.xl C.yl) (t^2))
  have hq0 : 0≤qy+L := by
    have hh := (lens_pos_and_y g Hq).2.1
    linarith only [hh]
  have hm := (C.endpoint_dist_bound g.hL hpB hq0 hLL hRR)
  have hM : M<s^2 := (max_lt_iff).mpr ⟨hl,sq_strict g.ht.le hs⟩
  rw [ordinary_sqDist_swap px py qx qy]
  exact hm.trans_lt hM

end BlueP132ArcKernel
namespace BlueP132BFrame
open BlueP132ArcKernel (AnchorHyp sqDist)

theorem AnchorFrame.canonical_hyp {z a b : Plane} {D t : ℝ}
    (F : AnchorFrame z a b D t) (hD : 0 < D) (ht : 0 < t) (htD : t < D) :
    AnchorHyp t F.h (D/2) (Real.sqrt 3) := by
  have hk2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk : 1 < Real.sqrt 3 := by
    by_contra! hh
    have hm : 0 ≤ (1-Real.sqrt 3)*(1+Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr hh) (by linarith [Real.sqrt_nonneg 3])
    nlinarith only [hk2,hm]
  refine ⟨ht, by linarith only [hD], F.height_ge, by linarith only [htD], ?_, hk, hk2⟩
  nlinarith only [F.height_sq]

theorem AnchorFrame.lt_of_normalized_sq {z a b p q : Plane} {D t s : ℝ}
    (F : AnchorFrame z a b D t) (hs : 0 ≤ s)
    (h : sqDist (lensX F p) (lensY F p) (lensX F q) (lensY F q) < s^2) :
    dist p q < s := by
  have hd : dist p q ^ 2 < s^2 := by
    rw [← lens_metric F p q]
    exact h
  by_contra! hh
  have hm := mul_nonneg (sub_nonneg.mpr hh)
    (by linarith only [hs,hh] : 0 ≤ dist p q+s)
  nlinarith only [hd,hm]

end BlueP132BFrame

namespace BlueP132V1Assembly
open BlueP132BFrame (make lensX lensY into_three_disc_kernel sq_le_of_dist_le)
open BlueP132ArcKernel (ordinary_b_dist_lt_lens)

theorem Geometry.swap_anchors {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : Geometry A D s t z b a :=
  ⟨G.many,G.diam_mem,G.diam_max,G.blue_mem,G.blue_lt,G.blue_max,G.third_mem,
    G.third_lt,G.third_max,G.gap,G.wide,G.z_mem,G.b_mem,G.a_mem,G.zb,G.za,
    (dist_comm b a).trans G.ab,G.no_escape⟩

theorem Geometry.ordinary_b_to_common_lens
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a ≤ t) (hpb : dist p b = s)
    (hqa : dist q a ≤ t) (hqb : dist q b ≤ t) :
    dist p q < s := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  let F := make z a b D t hD G.za G.zb G.ab G.wide
  have g := F.canonical_hyp hD ht (G.third_lt.trans G.blue_lt)
  obtain ⟨hpZ,hpA,hpB⟩ := F.normalized_shell_distances (p:=p)
  have Hq := into_three_disc_kernel F (G.no_escape q hq) hqa hqb
  apply F.lt_of_normalized_sq hs.le
  exact ordinary_b_dist_lt_lens g G.third_lt (by linarith only [G.blue_lt])
    (by rw [hpB,hpb]) (hpA.trans_le (sq_le_of_dist_le hpa))
    (hpZ.trans_le (sq_le_of_dist_le (G.no_escape p hp))) Hq

theorem Geometry.ordinary_a_to_common_lens
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a = s) (hpb : dist p b ≤ t)
    (hqa : dist q a ≤ t) (hqb : dist q b ≤ t) :
    dist p q < s :=
  G.swap_anchors.ordinary_b_to_common_lens hp hq hpb hpa hqb hqa

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.ordinary_b_to_common_lens
#print axioms BlueP132V1Assembly.Geometry.ordinary_a_to_common_lens
namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.outside_not_in_anchorCore
    {A : Finset Plane} {D s : ℝ} {a b p : Plane}
    (hp : p ∈ A \ anchorCore A D s a b) :
    p ≠ a ∧ p ≠ b ∧ p ∉ redFan A D a b ∧ p ∉ redFan A D b a := by
  have hn := (Finset.mem_sdiff.mp hp).2
  simp only [anchorCore,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact ⟨hn.1.1.1.1,hn.1.1.1.2,hn.1.1.2,hn.1.2⟩

theorem Geometry.two_red_children_cannot_share_outside_red
    {A : Finset Plane} {D s t : ℝ} {z a b c x u v : Plane}
    (G : Geometry A D s t z a b)
    (hc : c ∈ A) (hx : x ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hcx : c ≠ x) (huv : u ≠ v)
    (hcu : dist c u = D) (hcv : dist c v = D)
    (hxu : dist x u = D) (hxv : dist x v = D) : False :=
  BlueP132BFrame.no_blue_C4 c u x v D D hcx huv hcu ((dist_comm u x).trans hxu)
    hxv ((dist_comm v c).trans hcv)
    (pair_len_le G hc hx hcx) (pair_len_le G hu hv huv)
    (by nlinarith only [sq_pos_of_pos (positive_radius G.diam_mem)])

theorem Geometry.outside_cannot_attach_to_both_fans
    {A : Finset Plane} {D s t : ℝ} {z a b p u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D b a)
    (hpu : dist p u = D) (hpv : dist p v = D) : False := by
  obtain ⟨hna,hnb,hnU,hnV⟩ := Geometry.outside_not_in_anchorCore hp
  have hD := positive_radius G.diam_mem
  have huv : u ≠ v := by
    intro h
    subst v
    exact Finset.disjoint_left.mp (G.red_fans_disjoint_of_no_odd hodd) hu hv
  have hnpU : p ≠ u := fun h => hnU (by simpa only [h] using hu)
  have hnpV : p ≠ v := fun h => hnV (by simpa only [h] using hv)
  obtain ⟨hum,hub,hau⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvm,hva,hbv⟩ := Finset.mem_filter.mp hv
  have sep (x y : Plane) (h : dist x y = D) : x ≠ y := by
    intro he
    subst y
    rw [dist_self] at h
    exact (ne_of_gt hD) h.symm
  have haU := sep a u hau
  have hbV := sep b v hbv
  have hab := sep a b G.ab
  apply hodd
  refine ⟨5,by decide,⟨2,rfl⟩,![a,u,p,v,b],?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Ne.symm hna,Ne.symm hnb,Ne.symm hub,Ne.symm hva,Ne.symm hab,
        Ne.symm hnpU,Ne.symm hnpV,Ne.symm huv,Ne.symm haU,Ne.symm hbV]
  · intro i
    have hpA := (Finset.mem_sdiff.mp hp).1
    have haA := G.a_mem
    have hbA := G.b_mem
    fin_cases i <;> simp_all
  · intro i
    have h₀ := G.ab
    have h₁ := (dist_comm u p).trans hpu
    have h₂ := (dist_comm v b).trans hbv
    have h₃ := (dist_comm b a).trans h₀
    fin_cases i <;> norm_num [fnext] <;> assumption

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.outside_cannot_attach_to_both_fans

/- Append after ordinary b-bracket stage 1, in the same file.
   P132 ordinary-ordinary, algebraic same-anchor and endpoint-pair reduction.
   Uses no trig, search, or ordinary-to-K claim. -/
namespace BlueP132ArcKernel

private theorem ordinarySqLt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a^2<b^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith only [ha,hab])]

private theorem ordinarySqLe {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a^2≤b^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith only [ha,hab])]

private theorem ordinarySqDistSymm (a b x y : ℝ) :
    sqDist a b x y = sqDist x y a b := by unfold sqDist; ring

private theorem ordinary_right_line {t h L k s x y : ℝ}
    (g : AnchorHyp t h L k)
    (hn : sqNorm x y=t^2) (hc : sqDist h (-L) x y=s^2) :
    -h*(x-h)+L*(y+L)=s^2/2 := by
  unfold sqNorm at hn
  unfold sqDist at hc
  nlinarith only [hn,hc,g.hn]

/-- The fields of an ordinary bracket determine all four endpoints,
    independently of the enclosed ordinary point or the constructor. -/
theorem OrdinaryBBracket.same_endpoints
    {t h L k s px py qx qy : ℝ} (C : OrdinaryBBracket t h L s px py)
    (E : OrdinaryBBracket t h L s qx qy) (g : AnchorHyp t h L k) :
    C.xl=E.xl ∧ C.yl=E.yl ∧ C.xr=E.xr ∧ C.yr=E.yr := by
  have hCLa := C.left_a
  have hCLb := C.left_b
  have hELa := E.left_a
  have hELb := E.left_b
  unfold sqDist at hCLa hCLb hELa hELb
  have hLy : C.yl=E.yl := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · nlinarith only [hCLa,hCLb,hELa,hELb,mul_pos g.hL (sub_pos.mpr hn)]
    · nlinarith only [hCLa,hCLb,hELa,hELb,mul_pos g.hL (sub_pos.mpr hn)]
  have hLx : C.xl=E.xl := by
    rw [hLy] at hCLa
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · have hs := ordinarySqLt (sub_nonneg.mpr E.left_x)
        (show h-E.xl < h-C.xl by linarith only [hn])
      nlinarith only [hs,hCLa,hELa]
    · have hs := ordinarySqLt (sub_nonneg.mpr C.left_x)
        (show h-C.xl < h-E.xl by linarith only [hn])
      nlinarith only [hs,hCLa,hELa]
  have hCRline := ordinary_right_line g C.right_z C.right_b
  have hERline := ordinary_right_line g E.right_z E.right_b
  have hCRnorm := C.right_z
  have hERnorm := E.right_z
  unfold sqNorm at hCRnorm hERnorm
  have hh : 0<h := g.hL.trans_le g.hh
  have hRx : C.xr=E.xr := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · have hx := ordinarySqLt ((hh.trans C.right_x).le) hn
      have hY : C.yr<E.yr := by
        by_contra! hbad
        nlinarith only [hCRline,hERline,mul_pos hh (sub_pos.mpr hn),
          mul_nonneg g.hL.le (sub_nonneg.mpr hbad)]
      have hy := ordinarySqLt C.right_y.le hY
      nlinarith only [hCRnorm,hERnorm,hx,hy]
    · have hx := ordinarySqLt ((hh.trans E.right_x).le) hn
      have hY : E.yr<C.yr := by
        by_contra! hbad
        nlinarith only [hCRline,hERline,mul_pos hh (sub_pos.mpr hn),
          mul_nonneg g.hL.le (sub_nonneg.mpr hbad)]
      have hy := ordinarySqLt E.right_y.le hY
      nlinarith only [hCRnorm,hERnorm,hx,hy]
  have hRy : C.yr=E.yr := by
    rw [hRx] at hCRline
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · nlinarith only [hCRline,hERline,mul_pos g.hL (sub_pos.mpr hn)]
    · nlinarith only [hCRline,hERline,mul_pos g.hL (sub_pos.mpr hn)]
  exact ⟨hLx,hLy,hRx,hRy⟩

/-- The two ends of one ordinary b-contact arc are strictly closer than s. -/
theorem OrdinaryBBracket.left_right_lt
    {t h L k s px py : ℝ} (C : OrdinaryBBracket t h L s px py)
    (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L) :
    sqDist C.xl C.yl C.xr C.yr < s^2 := by
  let M : ℝ := s*h/t
  let Z : ℝ := s*L/t
  let vx : ℝ := C.xr-h
  let vy : ℝ := C.yr+L
  let wx : ℝ := C.xl-h
  let wy : ℝ := C.yl+L
  have hs0 : 0<s := g.ht.trans hs
  have hh : 0<h := g.hL.trans_le g.hh
  have hM : 0≤M := div_nonneg (mul_nonneg hs0.le hh.le) g.ht.le
  have hZ : 0≤Z := div_nonneg (mul_nonneg hs0.le g.hL.le) g.ht.le
  have hVy : 0≤vy := by dsimp [vy]; linarith only [C.right_y,g.hL]
  have hWy : 0≤wy := by dsimp [wy]; linarith only [C.left_y,g.hL]
  have hU : sqNorm (-M) Z=s^2 := by
    dsimp only [sqNorm,M,Z]
    field_simp [g.ht.ne'] <;> linear_combination g.hn
  have hW : sqNorm wx wy=s^2 := by
    have he := C.left_b
    unfold sqDist at he
    dsimp only [sqNorm,wx,wy]
    linear_combination he
  have hV : sqNorm vx vy=s^2 := by
    have he := C.right_b
    unfold sqDist at he
    dsimp only [sqNorm,vx,vy]
    linear_combination he
  have hYeq : 4*L*C.yl=s^2-t^2 := by
    have ha := C.left_a
    have hb := C.left_b
    unfold sqDist at ha hb
    linear_combination hb-ha
  have hZwy : Z≤wy := by
    dsimp only [Z,wy]
    apply (div_le_iff₀ g.ht).2
    have hL2 := ordinarySqLe g.hL.le g.hh
    have hp : 0≤(s-t)*(t*(s+t)-4*L^2) :=
      mul_nonneg (sub_nonneg.mpr hs.le)
        (by nlinarith only [hL2,g.hn,mul_nonneg g.ht.le (sub_nonneg.mpr hs.le)])
    have he : (s-t)*(t*(s+t)-4*L^2)=4*L*(t*(C.yl+L)-s*L) := by
      linear_combination (-t)*hYeq
    by_contra! hn
    have hb := mul_pos (show 0<4*L by linarith only [g.hL]) (sub_pos.mpr hn)
    nlinarith only [hp,he,hb]
  have hXW : -M≤wx := by
    by_contra! hn
    have hx := ordinarySqLt hM (show M < -wx by linarith only [hn])
    have hy := ordinarySqLe hZ hZwy
    unfold sqNorm at hU hW
    nlinarith only [hx,hy,hU,hW]
  have hXV : wx≤vx := by
    dsimp [wx,vx]
    linarith only [C.left_x,C.right_x]
  have hD : 0<vx-(-M) := by
    have huv : 0<vx := sub_pos.mpr C.right_x
    linarith only [huv,hM]
  let A := (vx-wx)/(vx-(-M))
  let B := (wx-(-M))/(vx-(-M))
  have hA : 0≤A := div_nonneg (sub_nonneg.mpr hXV) hD.le
  have hB : 0≤B := div_nonneg (sub_nonneg.mpr hXW) hD.le
  have hAB : A+B=1 := by dsimp only [A,B]; field_simp [hD.ne'] <;> ring
  have hMix : wx=A*(-M)+B*vx := by dsimp only [A,B]; field_simp [hD.ne'] <;> ring
  have hLine : -h*vx+L*vy=s^2/2 := ordinary_right_line g C.right_z C.right_b
  have hdot : dot vx vy (-M) Z=(s/t)*(s^2/2) := by
    calc
      dot vx vy (-M) Z=(s/t)*(-h*vx+L*vy) := by
        dsimp only [dot,M,Z]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hLine]
  have hst : 1 < s/t := (lt_div_iff₀ g.ht).2 (by simpa using hs)
  have hth : 0<s^2/2 := by
    nlinarith only [mul_pos hs0 hs0]
  have hdotGt : s^2/2 < dot vx vy (-M) Z := by
    rw [hdot]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hst hth
  have huv : sqDist vx vy (-M) Z=2*s^2-2*dot vx vy (-M) Z := by
    unfold sqDist dot
    unfold sqNorm at hU hV
    linear_combination hU+hV
  have hvv : sqDist vx vy vx vy=0 := by simp [sqDist]
  let Q := max (sqDist vx vy (-M) Z) (sqDist vx vy vx vy)
  have hQ : Q<s^2 := by
    apply max_lt
    · linarith only [huv,hdotGt]
    · rw [hvv]; nlinarith only [mul_pos hs0 hs0]
  have hF := same_half_circle_dist_endpoint_bound s Q
    (-M) Z vx vy wx wy vx vy A B hA hB hAB hU hV hW hMix
    hZ hVy hWy hVy (le_max_left _ _) (le_max_right _ _)
  calc
    sqDist C.xl C.yl C.xr C.yr = sqDist vx vy wx wy := by
      dsimp only [sqDist,vx,vy,wx,wy]
      ring
    _ ≤ Q := hF
    _ < s^2 := hQ

private theorem ordinaryReflectSwap (e a b x y : ℝ) (he : e^2=1) :
    sqDist x (e*y) a b = sqDist a (e*b) x y := by
  unfold sqDist
  linear_combination (y^2-b^2)*he

/-- Apply the endpoint maximum twice, with an optional vertical reflection.
    Output is still bounded by the *same* numerical threshold M. -/
theorem OrdinaryBBracket.two_endpoint_dist_bound
    {t h L s px py qx qy e M : ℝ}
    (C : OrdinaryBBracket t h L s px py) (E : OrdinaryBBracket t h L s qx qy)
    (hL : 0<L) (hp : sqDist h (-L) px py=s^2) (hq : sqDist h (-L) qx qy=s^2)
    (he : e^2=1) (hQ : 0≤e*qy+L) (hCL : 0≤e*C.yl+L) (hCR : 0≤e*C.yr+L)
    (hLL : sqDist (C.xl) (e*C.yl) E.xl E.yl≤M)
    (hLR : sqDist (C.xl) (e*C.yl) E.xr E.yr≤M)
    (hRL : sqDist (C.xr) (e*C.yr) E.xl E.yl≤M)
    (hRR : sqDist (C.xr) (e*C.yr) E.xr E.yr≤M) :
    sqDist qx (e*qy) px py≤M := by
  apply C.endpoint_dist_bound hL hp hQ
  · rw [ordinaryReflectSwap e C.xl C.yl qx qy he]
    exact E.endpoint_dist_bound hL hq hCL hLL hLR
  · rw [ordinaryReflectSwap e C.xr C.yr qx qy he]
    exact E.endpoint_dist_bound hL hq hCR hRL hRR

/-- Shared checked wrapper shape for two ordinary neighbors of b.
    Reflect both points to obtain the analogous statement at a. -/
theorem OrdinaryBBracket.same_anchor_lt
    {t h L k s px py qx qy : ℝ}
    (C : OrdinaryBBracket t h L s px py) (E : OrdinaryBBracket t h L s qx qy)
    (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hp : sqDist h (-L) px py=s^2) (hq : sqDist h (-L) qx qy=s^2) :
    sqDist qx qy px py<s^2 := by
  have hcorner := C.left_right_lt g hs hsD
  let M := max 0 (sqDist C.xl C.yl C.xr C.yr)
  have hM : M<s^2 := max_lt (pow_pos (g.ht.trans hs) 2) hcorner
  obtain ⟨hXL,hYL,hXR,hYR⟩ := C.same_endpoints E g
  have hqy : 0≤1*qy+L := by linarith only [E.py_left,E.left_y,g.hL]
  have hly : 0≤1*C.yl+L := by linarith only [C.left_y,g.hL]
  have hry : 0≤1*C.yr+L := by linarith only [C.right_y,g.hL]
  have h := C.two_endpoint_dist_bound E g.hL hp hq (e:=1) (M:=M)
    (by norm_num) hqy hly hry
  have h0 : 0≤M := le_max_left _ _
  have h01 : sqDist C.xl C.yl C.xr C.yr≤M := le_max_right _ _
  have h1 : sqDist C.xl (1*C.yl) E.xl E.yl≤M := by
    rw [one_mul,←hXL,←hYL]
    simpa [sqDist] using h0
  have h2 : sqDist C.xl (1*C.yl) E.xr E.yr≤M := by
    simpa only [one_mul,←hXR,←hYR] using h01
  have h3 : sqDist C.xr (1*C.yr) E.xl E.yl≤M := by
    simpa only [one_mul,←hXL,←hYL,ordinarySqDistSymm C.xr C.yr C.xl C.yl] using h01
  have h4 : sqDist C.xr (1*C.yr) E.xr E.yr≤M := by
    rw [one_mul,←hXR,←hYR]
    simpa [sqDist] using h0
  have hh := h h1 h2 h3 h4
  simpa only [one_mul] using hh.trans_lt hM

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.OrdinaryBBracket.same_anchor_lt

/- Append after ordinary-two-points-same-anchor-stage2-draft.
   Checked stage1 bracket and the stage2 two-end maximum are the only
   geometric interfaces. No ordinary-to-common-lens arguments. -/
namespace BlueP132ArcKernel

private theorem ordinary_b_height {h L s x y : ℝ} (hs : 0<s)
    (hb : sqDist h (-L) x y=s^2) : y+L≤s := by
  by_contra! hn
  have hsq := ordinarySqLt hs.le hn
  unfold sqDist at hb
  nlinarith only [hsq,hb,sq_nonneg (h-x)]

private theorem ordinary_reflected_corner_lt {h L s x y : ℝ}
    (hs : 0<s) (hsD : s<2*L) (hy : 0<y)
    (hb : sqDist h (-L) x y=s^2) :
    sqDist x (-y) x y<s^2 := by
  have hY := ordinary_b_height hs hb
  have hsq := ordinarySqLt (show 0≤2*y by linarith only [hy])
    (show 2*y<s by linarith only [hY,hsD])
  unfold sqDist
  nlinarith only [hsq]

/-- Equal-shell secant slope and the left ordinary corner projection. -/
theorem OrdinaryBBracket.right_mirror_left_lt
    {t h L k s px py qx qy : ℝ}
    (C : OrdinaryBBracket t h L s px py) (E : OrdinaryBBracket t h L s qx qy)
    (g : AnchorHyp t h L k) :
    sqDist C.xr C.yr E.xl (-E.yl)<s^2 := by
  have hn := C.right_z
  unfold sqNorm at hn
  have hDx : 0<C.xr-h := sub_pos.mpr C.right_x
  have hChord : (C.xr-h)*(C.xr+h)=(L-C.yr)*(L+C.yr) := by
    linear_combination hn-g.hn
  have hSum : L+C.yr<C.xr+h := by
    linarith only [C.right_x,C.right_y_lt,g.hh]
  have hSlope : C.xr-h<L-C.yr := by
    by_contra! hnSlope
    have hlt := mul_lt_mul_of_pos_left hSum hDx
    have hle := mul_le_mul_of_nonneg_right hnSlope
      (show 0≤L+C.yr by linarith only [g.hL,C.right_y])
    linarith only [hChord,hlt,hle]
  have hLeftA := E.left_a
  have hLeftB := E.left_b
  unfold sqDist at hLeftA hLeftB
  have hLproj : E.xl^2+E.yl^2=2*(h*E.xl+L*E.yl) := by
    linear_combination hLeftA-g.hn
  have hProj : 0≤E.xl+E.yl := by
    by_contra! hb
    have hneg := mul_neg_of_pos_of_neg (g.hL.trans_le g.hh) hb
    have hp := mul_nonneg (sub_nonneg.mpr g.hh) E.left_y.le
    nlinarith only [hLproj,hneg,hp,sq_nonneg E.xl,sq_nonneg E.yl]
  have hPos : 0<(C.xr-h)*E.xl+(L-C.yr)*E.yl := by
    have hm := mul_nonneg hDx.le hProj
    have hp := mul_pos (sub_pos.mpr hSlope) E.left_y
    nlinarith only [hm,hp]
  have he :
      sqDist C.xr C.yr E.xl (-E.yl)=
        s^2-2*((C.xr-h)*E.xl+(L-C.yr)*E.yl) := by
    unfold sqDist
    linear_combination hn-g.hn+hLeftB
  linarith only [he,hPos]

private theorem ordinaryReflectBoth (a b x y : ℝ) :
    sqDist a (-b) x y = sqDist a b x (-y) := by unfold sqDist; ring

/-- Two opposite ordinary anchor neighbors: represent the a-neighbor as
    the vertical reflection of a second b-neighbor E. -/
theorem OrdinaryBBracket.mirror_anchor_lt
    {t h L k s px py qx qy : ℝ}
    (C : OrdinaryBBracket t h L s px py) (E : OrdinaryBBracket t h L s qx qy)
    (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hp : sqDist h (-L) px py=s^2) (hq : sqDist h (-L) qx qy=s^2) :
    sqDist qx (-qy) px py<s^2 := by
  have hs0 : 0<s := g.ht.trans hs
  obtain ⟨hXL,hYL,hXR,hYR⟩ := C.same_endpoints E g
  let LL := sqDist C.xl (-C.yl) E.xl E.yl
  let LR := sqDist C.xl (-C.yl) E.xr E.yr
  let RL := sqDist C.xr (-C.yr) E.xl E.yl
  let RR := sqDist C.xr (-C.yr) E.xr E.yr
  let M := max (max LL LR) (max RL RR)
  have hLL : LL<s^2 := by
    dsimp only [LL]
    rw [←hXL,←hYL]
    exact ordinary_reflected_corner_lt hs0 hsD C.left_y C.left_b
  have hLR : LR<s^2 := by
    dsimp only [LR]
    rw [ordinarySqDistSymm]
    exact E.right_mirror_left_lt C g
  have hRL : RL<s^2 := by
    dsimp only [RL]
    rw [ordinaryReflectBoth]
    exact C.right_mirror_left_lt E g
  have hRR : RR<s^2 := by
    dsimp only [RR]
    rw [←hXR,←hYR]
    exact ordinary_reflected_corner_lt hs0 hsD C.right_y C.right_b
  have hM : M<s^2 := max_lt (max_lt hLL hLR) (max_lt hRL hRR)
  have hyQ := ordinary_b_height hs0 hq
  have hyL := ordinary_b_height hs0 C.left_b
  have hQ : 0≤(-1:ℝ)*qy+L := by linarith only [hyQ,hsD]
  have hCL : 0≤(-1:ℝ)*C.yl+L := by linarith only [hyL,hsD]
  have hCR : 0≤(-1:ℝ)*C.yr+L := by linarith only [C.right_y_lt]
  have hLLM : LL≤M := (le_max_left LL LR).trans (le_max_left _ _)
  have hLRM : LR≤M := (le_max_right LL LR).trans (le_max_left _ _)
  have hRLM : RL≤M := (le_max_left RL RR).trans (le_max_right _ _)
  have hRRM : RR≤M := (le_max_right RL RR).trans (le_max_right _ _)
  have h := C.two_endpoint_dist_bound E g.hL hp hq (e:=-1) (M:=M)
    (by norm_num) hQ hCL hCR
    (by simpa only [LL,neg_mul,one_mul] using hLLM)
    (by simpa only [LR,neg_mul,one_mul] using hLRM)
    (by simpa only [RL,neg_mul,one_mul] using hRLM)
    (by simpa only [RR,neg_mul,one_mul] using hRRM)
  simpa only [neg_mul,one_mul] using h.trans_lt hM

/-- Exact scalar statement for two ordinary lower-anchor contacts. -/
theorem ordinary_b_pair_sq_lt
    {t h L k s px py qx qy : ℝ} (g : AnchorHyp t h L k)
    (hs : t<s) (hsD : s<2*L)
    (hpB : sqDist h (-L) px py=s^2) (hpA : sqDist h L px py≤t^2)
    (hpZ : sqNorm px py≤t^2)
    (hqB : sqDist h (-L) qx qy=s^2) (hqA : sqDist h L qx qy≤t^2)
    (hqZ : sqNorm qx qy≤t^2) :
    sqDist qx qy px py<s^2 :=
  (ordinary_b_bracket g hs hsD hpB hpA hpZ).same_anchor_lt
    (ordinary_b_bracket g hs hsD hqB hqA hqZ) g hs hsD hpB hqB

/-- Exact scalar statement for an ordinary lower-anchor contact p and an
    ordinary upper-anchor contact q. -/
theorem ordinary_opposite_pair_sq_lt
    {t h L k s px py qx qy : ℝ} (g : AnchorHyp t h L k)
    (hs : t<s) (hsD : s<2*L)
    (hpB : sqDist h (-L) px py=s^2) (hpA : sqDist h L px py≤t^2)
    (hpZ : sqNorm px py≤t^2)
    (hqA : sqDist h L qx qy=s^2) (hqB : sqDist h (-L) qx qy≤t^2)
    (hqZ : sqNorm qx qy≤t^2) :
    sqDist qx qy px py<s^2 := by
  have hqA' : sqDist h (-L) qx (-qy)=s^2 := by
    unfold sqDist at hqA ⊢
    linear_combination hqA
  have hqB' : sqDist h L qx (-qy)≤t^2 := by
    unfold sqDist at hqB ⊢
    nlinarith only [hqB]
  have hqZ' : sqNorm qx (-qy)≤t^2 := by
    unfold sqNorm at hqZ ⊢
    nlinarith only [hqZ]
  have h := (ordinary_b_bracket g hs hsD hpB hpA hpZ).mirror_anchor_lt
    (ordinary_b_bracket g hs hsD hqA' hqB' hqZ') g hs hsD hpB hqA'
  simpa only [neg_neg] using h

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.ordinary_b_pair_sq_lt
#print axioms BlueP132ArcKernel.ordinary_opposite_pair_sq_lt
namespace BlueP132V1Assembly

/-- Only ordinary/ordinary comparisons are left to supply.  The proofs for
    common-lens/lens and ordinary/lens are already attached to frozen Geometry. -/
theorem Geometry.outside_anchorCore_blue_independent
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (hAA : ∀ p ∈ A, ∀ q ∈ A, dist p a = s → dist p b ≤ t →
      dist q a = s → dist q b ≤ t → dist p q < s)
    (hBB : ∀ p ∈ A, ∀ q ∈ A, dist p a ≤ t → dist p b = s →
      dist q a ≤ t → dist q b = s → dist p q < s)
    (hAB : ∀ p ∈ A, ∀ q ∈ A, dist p a = s → dist p b ≤ t →
      dist q a ≤ t → dist q b = s → dist p q < s)
    {p q : Plane} (hp : p ∈ A \ anchorCore A D s a b)
    (hq : q ∈ A \ anchorCore A D s a b) : dist p q < s := by
  have hpA := (Finset.mem_sdiff.mp hp).1
  have hqA := (Finset.mem_sdiff.mp hq).1
  rcases G.outside_anchorCore_class hp with ⟨hpa,hpb⟩ | ⟨hpa,hpb⟩ | ⟨hpa,hpb⟩
  · rcases G.outside_anchorCore_class hq with ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩
    · exact (G.three_anchor_lens_le hpA hqA hpa hpb hqa hqb).trans_lt G.third_lt
    · rw [dist_comm]
      exact G.ordinary_a_to_common_lens hqA hpA hqa hqb hpa hpb
    · rw [dist_comm]
      exact G.ordinary_b_to_common_lens hqA hpA hqa hqb hpa hpb
  · rcases G.outside_anchorCore_class hq with ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩
    · exact G.ordinary_a_to_common_lens hpA hqA hpa hpb hqa hqb
    · exact hAA p hpA q hqA hpa hpb hqa hqb
    · exact hAB p hpA q hqA hpa hpb hqa hqb
  · rcases G.outside_anchorCore_class hq with ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩ | ⟨hqa,hqb⟩
    · exact G.ordinary_b_to_common_lens hpA hqA hpa hpb hqa hqb
    · rw [dist_comm]
      exact hAB q hqA p hpA hqa hqb hpa hpb
    · exact hBB p hpA q hqA hpa hpb hqa hqb

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.outside_anchorCore_blue_independent
namespace BlueP132V1Assembly

theorem Geometry.left_fan_dist_opposite_le_blue
    {A : Finset Plane} {D s t : ℝ} {z a b u : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hu : u ∈ redFan A D a b) : dist u b ≤ s := by
  obtain ⟨hm,hub,ha⟩ := Finset.mem_filter.mp hu
  apply G.non_diameter_dist_le_blue hm G.b_mem hub
  intro hd
  exact hodd (oddRedCycle_of_triangle (positive_radius G.diam_mem) G.a_mem hm G.b_mem ha hd
    ((dist_comm b a).trans G.ab))

theorem Geometry.left_fan_pair_lt_far_anchor_distance
    {A : Finset Plane} {D s t : ℝ} {z a b u w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hu : u ∈ redFan A D a b) (hw : w ∈ redFan A D a b)
    (hub : dist u b ≤ s) (hwb : dist w b ≤ s)
    (horder : dist u b ≤ dist w b) :
    dist u w < dist w b := by
  obtain ⟨hXu,hYu,hu'⟩ := G.redFan_left_coords F hu hub
  obtain ⟨hXw,hYw,hw'⟩ := G.redFan_left_coords F hw hwb
  have hD := positive_radius G.diam_mem
  have hb (p : Plane) : (F.X p-D)^2+(F.Y p)^2 = dist p b ^ 2 := by
    simpa [BlueP132BFrame.Sq,F.Xb,F.Yb] using F.metric p b
  have hs := BlueP132BFrame.sq_le_of_dist_le horder
  have hX : F.X w ≤ F.X u := by
    by_contra! h
    have hm := mul_pos hD (sub_pos.mpr h)
    nlinarith only [hu',hw',hb u,hb w,hs,hm]
  have hp := BlueP132BFrame.same_fan_pair_sq_lt_anchor hD hXw hXu hYw hYu hX hw' hu'
  have hqb : BlueP132BFrame.Sq (F.X w) (F.Y w) D 0 = dist w b ^ 2 := by
    simpa only [F.Xb,F.Yb] using F.metric w b
  rw [F.metric w u,hqb,dist_comm w u] at hp
  by_contra! hm
  exact (not_le_of_gt hp) (BlueP132BFrame.sq_le_of_dist_le hm)

/-- On a left red fan, no nonextreme vertex can reach a short or diameter
    contact unless one of the two extreme vertices is farther away. -/
theorem Geometry.left_fan_extreme_contact
    {A : Finset Plane} {D s t d : ℝ} {z a b q u w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hu : u ∈ redFan A D a b) (hw : w ∈ redFan A D a b)
    (horder : dist u b ≤ dist w b) (hne : q ≠ a)
    (hqu : dist q u = d) (hqb : dist q b ≤ d) (hqw : dist q w ≤ d) (hd : d ≤ D) :
    u = w := by
  obtain ⟨hwm,hwn,hwa⟩ := Finset.mem_filter.mp hw
  obtain ⟨hum,hun,hua⟩ := Finset.mem_filter.mp hu
  have hD := positive_radius G.diam_mem
  have hds : dist b w ≤ D := pair_len_le G G.b_mem hwm (Ne.symm hwn)
  have hg := BlueP132BFrame.sq_le_of_dist_le hds
  have hwide : dist b w ^ 2 ≤ 2*D^2 := by nlinarith only [hg,sq_nonneg D]
  have hU := G.left_fan_dist_opposite_le_blue hodd hu
  have hW := G.left_fan_dist_opposite_le_blue hodd hw
  have huw : dist u w ≤ dist b w := by
    rw [dist_comm b w]
    exact (G.left_fan_pair_lt_far_anchor_distance F hu hw hU hW horder).le
  have hd0 : 0 ≤ d := by rw [← hqu]; exact dist_nonneg
  have h := BlueP132WideChord.shorter_shell_contact_is_one_of_extreme_neighbours
    a b w u q D (dist b w) d hD (dist_pos.mpr (Ne.symm hwn)) hwide hd0 hd
    ((dist_comm b a).trans G.ab) ((dist_comm w a).trans hwa)
    ((dist_comm u a).trans hua) rfl (by rw [dist_comm b w]; exact horder)
    huw hne hqu hqb hqw
  exact h.resolve_left hun

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_fan_extreme_contact

#print axioms BlueP132ArcKernel.ordinary_b_dist_lt_lens
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (make sq_le_of_dist_le)
open BlueP132ArcKernel (ordinary_b_pair_sq_lt ordinary_opposite_pair_sq_lt)

theorem Geometry.ordinary_b_pair
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a ≤ t) (hpb : dist p b = s)
    (hqa : dist q a ≤ t) (hqb : dist q b = s) : dist p q < s := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  let F := make z a b D t hD G.za G.zb G.ab G.wide
  have g := F.canonical_hyp hD ht (G.third_lt.trans G.blue_lt)
  obtain ⟨hpZ,hpA,hpB⟩ := F.normalized_shell_distances (p:=p)
  obtain ⟨hqZ,hqA,hqB⟩ := F.normalized_shell_distances (p:=q)
  rw [dist_comm p q]
  apply F.lt_of_normalized_sq hs.le
  exact ordinary_b_pair_sq_lt g G.third_lt (by linarith only [G.blue_lt])
    (by rw [hpB,hpb]) (hpA.trans_le (sq_le_of_dist_le hpa))
    (hpZ.trans_le (sq_le_of_dist_le (G.no_escape p hp)))
    (by rw [hqB,hqb]) (hqA.trans_le (sq_le_of_dist_le hqa))
    (hqZ.trans_le (sq_le_of_dist_le (G.no_escape q hq)))

theorem Geometry.ordinary_ba_pair
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p ∈ A) (hq : q ∈ A)
    (hpa : dist p a ≤ t) (hpb : dist p b = s)
    (hqa : dist q a = s) (hqb : dist q b ≤ t) : dist p q < s := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  let F := make z a b D t hD G.za G.zb G.ab G.wide
  have g := F.canonical_hyp hD ht (G.third_lt.trans G.blue_lt)
  obtain ⟨hpZ,hpA,hpB⟩ := F.normalized_shell_distances (p:=p)
  obtain ⟨hqZ,hqA,hqB⟩ := F.normalized_shell_distances (p:=q)
  rw [dist_comm p q]
  apply F.lt_of_normalized_sq hs.le
  exact ordinary_opposite_pair_sq_lt g G.third_lt (by linarith only [G.blue_lt])
    (by rw [hpB,hpb]) (hpA.trans_le (sq_le_of_dist_le hpa))
    (hpZ.trans_le (sq_le_of_dist_le (G.no_escape p hp)))
    (by rw [hqA,hqa]) (hqB.trans_le (sq_le_of_dist_le hqb))
    (hqZ.trans_le (sq_le_of_dist_le (G.no_escape q hq)))

theorem Geometry.anchor_outside_strict_lt
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane} (G : Geometry A D s t z a b)
    (hp : p ∈ A \ anchorCore A D s a b) (hq : q ∈ A \ anchorCore A D s a b) :
    dist p q < s := by
  apply G.outside_anchorCore_blue_independent _ _ _ hp hq
  · intro x hx y hy hxa hxb hya hyb
    exact G.swap_anchors.ordinary_b_pair hx hy hxb hxa hyb hya
  · intro x hx y hy hxa hxb hya hyb
    exact G.ordinary_b_pair hx hy hxa hxb hya hyb
  · intro x hx y hy hxa hxb hya hyb
    rw [dist_comm]
    exact G.ordinary_ba_pair hy hx hya hyb hxa hxb

theorem Geometry.forest_anchor_budget_suffices
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (P : Finset (Finset Plane))
    (hslots : ∀ q ∈ A \ anchorCore A D s a b,
      ∀ u ∈ neighborsAt (anchorCore A D s a b) s q,
      ∀ v ∈ neighborsAt (anchorCore A D s a b) s q,
      u ≠ v → ({u,v} : Finset Plane) ∈ P)
    (hpay : (innerUp A (anchorCore A D s a b) s).card + P.card ≤
      (anchorCore A D s a b).card + 1) : (blueUp A s).card ≤ A.card := by
  apply close_from_slot_budget G (Finset.union_sdiff_of_subset G.anchorCore_subset)
    Finset.disjoint_sdiff G.center_outside_anchorCore _ P hslots hpay
  intro p hp q hq
  exact ne_of_lt (G.anchor_outside_strict_lt hp hq)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.anchor_outside_strict_lt
#print axioms BlueP132V1Assembly.Geometry.forest_anchor_budget_suffices
namespace BlueP132V1Assembly

theorem Geometry.left_fan_opposite_dist_unique
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D a b)
    (hUV : dist u b = dist v b) : u = v := by
  have hD := positive_radius G.diam_mem
  let F := BlueP132BFrame.make z a b D t hD G.za G.zb G.ab G.wide
  obtain ⟨hXu,hYu,hu'⟩ := G.redFan_left_coords F hu (G.left_fan_dist_opposite_le_blue hodd hu)
  obtain ⟨hXv,hYv,hv'⟩ := G.redFan_left_coords F hv (G.left_fan_dist_opposite_le_blue hodd hv)
  have hb (p : Plane) : (F.X p-D)^2+(F.Y p)^2 = dist p b ^ 2 := by
    simpa [BlueP132BFrame.Sq,F.Xb,F.Yb] using F.metric p b
  have huB := hb u
  have hvB := hb v
  rw [hUV] at huB
  have hX : F.X u = F.X v := by
    have hm : D*(F.X u-F.X v)=0 := by nlinarith only [hu',hv',huB,hvB]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hD.ne')
  have hY : F.Y u = F.Y v := by
    have hm : (F.Y u-F.Y v)*(F.Y u+F.Y v)=0 := by
      rw [hX] at hu'
      nlinarith only [hu',hv']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (add_pos hYu hYv).ne')
  have he := F.metric u v
  rw [hX,hY] at he
  have hp : dist u v ^ 2 = 0 := by simpa [BlueP132BFrame.Sq] using he.symm
  rw [pow_two] at hp
  exact dist_eq_zero.mp ((mul_eq_zero.mp hp).elim id id)

theorem Geometry.left_fan_blue_opposite_unique
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D a b)
    (hub : dist u b = s) (hvb : dist v b = s) : u = v :=
  G.left_fan_opposite_dist_unique hodd hu hv (hub.trans hvb.symm)

theorem Geometry.right_fan_blue_opposite_unique
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hu : u ∈ redFan A D b a) (hv : v ∈ redFan A D b a)
    (hua : dist u a = s) (hva : dist v a = s) : u = v :=
  G.swap_anchors.left_fan_blue_opposite_unique hodd hu hv hua hva

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_fan_blue_opposite_unique
#print axioms BlueP132V1Assembly.Geometry.right_fan_blue_opposite_unique
namespace BlueP132V1Assembly
open scoped Classical

/-- For an allowed set of unordered core edges, each ascending oriented blue
    edge contributes a different pair. This avoids enumerating actual points. -/
theorem innerUp_card_le_permitted_pairs
    {A T : Finset Plane} {s : ℝ} (P : Finset (Finset Plane))
    (h : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → dist p q = s → ({p,q} : Finset Plane) ∈ P) :
    (innerUp A T s).card ≤ P.card := by
  classical
  let f : Pairs → Finset Plane := fun p => {p.1,p.2}
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    change x ∈ innerUp A T s at hx
    obtain ⟨hup,hT⟩ := Finset.mem_filter.mp hx
    obtain ⟨hblue,_⟩ := Finset.mem_filter.mp hup
    obtain ⟨_,_,hneq,hd⟩ := mem_allBlue.mp hblue
    exact h x.1 hT.1 x.2 hT.2 hneq hd
  · intro x hx y hy he
    change x ∈ innerUp A T s at hx
    change y ∈ innerUp A T s at hy
    have hux := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1)
    have huy := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1)
    have hn := (mem_allBlue.mp hux.1).2.2.1
    change ({x.1,x.2} : Finset Plane) = {y.1,y.2} at he
    have e₁ : x.1 = y.1 ∨ x.1 = y.2 := by
      have hmem : x.1 ∈ ({y.1,y.2} : Finset Plane) := by rw [←he]; simp
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem
    have e₂ : x.2 = y.1 ∨ x.2 = y.2 := by
      have hmem : x.2 ∈ ({y.1,y.2} : Finset Plane) := by rw [←he]; simp
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem
    rcases e₁ with h₁ | h₁
    · refine Prod.ext h₁ (e₂.resolve_left ?_)
      exact fun h₂ => hn (h₁.trans h₂.symm)
    · have h₂ := e₂.resolve_right (fun h₂ => hn (h₁.trans h₂.symm))
      have hxlt := hux.2
      have hylt := huy.2
      rw [h₁,h₂] at hxlt
      exact ((not_lt_of_ge hylt.le) hxlt).elim

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.innerUp_card_le_permitted_pairs
namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.outside_no_double_anchor
    {A : Finset Plane} {D s t : ℝ} {z a b q : Plane}
    (G : Geometry A D s t z a b) (hq : q ∈ A \ anchorCore A D s a b)
    (ha : dist q a = s) (hb : dist q b = s) : False := by
  obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hq
  apply hn
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_filter.mpr ⟨hq,ha,hb⟩)

theorem Geometry.no_fans_no_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (hU : redFan A D a b = ∅) (hV : redFan A D b a = ∅)
    (hC : commonBlue A s a b = ∅) :
    (blueUp A s).card ≤ A.card := by
  classical
  have hT : anchorCore A D s a b = {a,b} := by simp [anchorCore,hU,hV,hC]
  apply G.forest_anchor_budget_suffices ∅
  · intro x hx u hu v hv huv
    obtain ⟨hu,huD⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hvD⟩ := Finset.mem_filter.mp hv
    rw [hT] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with h | h <;> rcases hv with h' | h'
    · exact (huv (h.trans h'.symm)).elim
    · exact (G.outside_no_double_anchor hx (h ▸ huD) (h' ▸ hvD)).elim
    · exact (G.outside_no_double_anchor hx (h' ▸ hvD) (h ▸ huD)).elim
    · exact (huv (h.trans h'.symm)).elim
  · have h := innerUp_card_le_permitted_pairs (A:=A) (T:=anchorCore A D s a b) (s:=s) ∅ ?_
    · simpa using (h.trans (Nat.zero_le ((anchorCore A D s a b).card + 1)))
    · intro u hu v hv huv hd
      rw [hT] at hu hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with h | h <;> rcases hv with h' | h'
      · exact (huv (h.trans h'.symm)).elim
      · rw [h,h',G.ab] at hd
        exact ((ne_of_lt G.blue_lt) hd.symm).elim
      · rw [h,h',dist_comm b a,G.ab] at hd
        exact ((ne_of_lt G.blue_lt) hd.symm).elim
      · exact (huv (h.trans h'.symm)).elim

theorem Geometry.no_fans_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b p₀ : Plane} (G : Geometry A D s t z a b)
    (hU : redFan A D a b = ∅) (hV : redFan A D b a = ∅)
    (hp₀ : p₀ ∈ commonBlue A s a b) :
    (blueUp A s).card ≤ A.card := by
  classical
  have hC : commonBlue A s a b = {p₀} := by
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp G.commonBlue_card_le_one q hq p₀ hp₀)
    · intro q hq
      have hh := Finset.mem_singleton.mp hq
      simpa only [hh] using hp₀
  have hT : anchorCore A D s a b = {a,b,p₀} := by
    ext x
    simp only [anchorCore,hU,hV,hC,Finset.union_empty,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  let P : Finset (Finset Plane) := {{a,p₀},{b,p₀}}
  have hPc : P.card ≤ 2 := by
    dsimp [P]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hs0 := positive_radius G.blue_mem
  obtain ⟨hp₀A,hp₀a,hp₀b⟩ := Finset.mem_filter.mp hp₀
  have hne₁ : a ≠ p₀ := by
    intro h
    rw [h,dist_self] at hp₀a
    exact hs0.ne' hp₀a.symm
  have hne₂ : b ≠ p₀ := by
    intro h
    rw [h,dist_self] at hp₀b
    exact hs0.ne' hp₀b.symm
  have hne₃ : a ≠ b := by
    intro h
    have hh := G.ab
    rw [h,dist_self] at hh
    exact (positive_radius G.diam_mem).ne' hh.symm
  have htcard : (anchorCore A D s a b).card = 3 := by
    rw [hT]
    simp [Finset.card_insert_of_notMem, hne₁,hne₂,hne₃]
  have slot (u v : Plane) (hu : u ∈ anchorCore A D s a b) (hv : v ∈ anchorCore A D s a b)
      (hne : u ≠ v) (hab : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
      ({u,v} : Finset Plane) ∈ P := by
    rw [hT] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with h | h | h <;> rcases hv with h' | h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · exact (hab (Or.inl ⟨h,h'⟩)).elim
    · simp [P,h,h']
    · exact (hab (Or.inr ⟨h,h'⟩)).elim
    · exact (hne (h.trans h'.symm)).elim
    · simp [P,h,h']
    · simp [P,h,h',Finset.pair_comm]
    · simp [P,h,h',Finset.pair_comm]
    · exact (hne (h.trans h'.symm)).elim
  apply G.forest_anchor_budget_suffices P
  · intro q hq u hu v hv hne
    obtain ⟨hu,hud⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hvd⟩ := Finset.mem_filter.mp hv
    refine slot u v hu hv hne ?_
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact G.outside_no_double_anchor hq hud hvd
    · exact G.outside_no_double_anchor hq hvd hud
  · have hi := innerUp_card_le_permitted_pairs (A:=A) (T:=anchorCore A D s a b) (s:=s) P ?_
    · omega
    · intro u hu v hv hne hd
      refine slot u v hu hv hne ?_
      rintro (⟨huEq,hvEq⟩ | ⟨huEq,hvEq⟩)
      · rw [huEq,hvEq,G.ab] at hd
        exact (ne_of_lt G.blue_lt) hd.symm
      · rw [huEq,hvEq,dist_comm b a,G.ab] at hd
        exact (ne_of_lt G.blue_lt) hd.symm

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.no_fans_no_common_budget
#print axioms BlueP132V1Assembly.Geometry.no_fans_common_budget
namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.left_fan_only_extreme_red_contact
    {A : Finset Plane} {D s t : ℝ} {z a b p u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hp : p ∈ A) (hna : p ≠ a)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hxmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b)
    (hpu : dist p u = D) : u = x := by
  have hxA := (Finset.mem_filter.mp hx).1
  exact G.left_fan_extreme_contact F hodd hu hx (hxmax u hu) hna hpu
    (G.pair_dist_le_diameter hp G.b_mem) (G.pair_dist_le_diameter hp hxA) le_rfl

/-- Any blue contact is the extreme red leaf, or a maximal leaf among
    those remaining after the extreme is removed. In the latter case the
    same point must be red to the extreme. -/
theorem Geometry.left_fan_blue_contact_extreme_or_runnerup
    {A : Finset Plane} {D s t : ℝ} {z a b p u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hp : p ∈ A) (hna : p ≠ a) (hnb : p ≠ b)
    (hpD : dist p b ≠ D)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hxmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b)
    (hpu : dist p u = s) :
    u = x ∨
      (dist p x = D ∧ u ≠ x ∧
        ∀ w ∈ (redFan A D a b).erase x, dist w b ≤ dist u b) := by
  have hpb := G.non_diameter_dist_le_blue hp G.b_mem hnb hpD
  have hxA := (Finset.mem_filter.mp hx).1
  by_cases hpx : dist p x = D
  · have hux : u ≠ x := by
      intro hh
      subst u
      exact (ne_of_lt G.blue_lt) (hpu.symm.trans hpx)
    refine Or.inr ⟨hpx,hux,?_⟩
    intro w hw
    obtain ⟨hwx,hw⟩ := Finset.mem_erase.mp hw
    have hwA := (Finset.mem_filter.mp hw).1
    have hnred : dist p w ≠ D := by
      intro hr
      exact hwx (G.left_fan_only_extreme_red_contact F hodd hp hna hw hx hxmax hr)
    have hpw : dist p w ≤ s := by
      by_cases he : p = w
      · subst w
        simpa using (positive_radius G.blue_mem).le
      · exact G.non_diameter_dist_le_blue hp hwA he hnred
    by_contra! hh
    have he := G.left_fan_extreme_contact F hodd hu hw hh.le hna hpu hpb hpw G.blue_lt.le
    rw [he] at hh
    exact (lt_irrefl _) hh
  · have hxs : dist p x ≤ s := by
      by_cases he : p = x
      · subst p
        simpa using (positive_radius G.blue_mem).le
      · exact G.non_diameter_dist_le_blue hp hxA he hpx
    exact Or.inl (G.left_fan_extreme_contact F hodd hu hx (hxmax u hu) hna hpu hpb hxs G.blue_lt.le)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_fan_blue_contact_extreme_or_runnerup
namespace BlueP132BFrame

theorem cap_blue_to_pole_not_long_to_fan
    {D s r X R U V : ℝ} (hD : 0 < D) (hs : 0 < s) (hsD : s < D)
    (hwide : D^2 < 2*s^2) (hr : 0 < r) (hR : 0 < R)
    (hr2 : r^2 = s^2-D^2/4)
    (hpole : Sq X (-R) (D/2) r = s^2)
    (hfan : U^2+V^2 = D^2) (hU : 0 < U) (hV : 0 < V)
    (hfar : Sq U V D 0 ≤ s^2) :
    Sq X (-R) U V < D^2 := by
  have hsum : X^2+R^2 = D*X-2*r*R := by
    unfold Sq at hpole
    nlinarith only [hpole,hr2]
  have hX : 0 < X := by
    have hh := mul_pos hr hR
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hD.le h
    nlinarith only [hsum,hh,h',sq_nonneg X,sq_nonneg R]
  have hDX : 2*r*R ≤ D*X := by nlinarith only [hsum,sq_nonneg X,sq_nonneg R]
  have hU' : 2*D*U ≥ 2*D^2-s^2 := by
    unfold Sq at hfar
    nlinarith only [hfar,hfan]
  have hUD : D < 2*U := by
    have hd := mul_pos (sub_pos.mpr hsD) (by linarith only [hs,hD] : 0 < D+s)
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr h)
    nlinarith only [hU',hd,hm]
  have hsq : Sq X (-R) U V = D^2+X*(D-2*U)+2*R*(V-r) := by
    unfold Sq
    linear_combination hsum+hfan
  by_cases hVr : V ≤ r
  · have h₁ := mul_neg_of_pos_of_neg hX (sub_neg.mpr hUD)
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr hVr)
    nlinarith only [hsq,h₁,h₂]
  · have hDs := mul_pos hs (sub_pos.mpr hsD)
    have hprod := mul_pos (sub_pos.mpr hsD)
      (by nlinarith only [hwide,hDs] : 0 < s^2+D*s-D^2)
    have hUP := mul_nonneg hs.le (sub_nonneg.mpr hU')
    have hSu : D^2 < 2*s*U := by
      by_contra! h
      have hm := mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr h)
      nlinarith only [hm,hprod,hUP]
    have hdS := mul_pos (sub_pos.mpr hSu)
      (by positivity : 0 < 2*s*U+D^2)
    have he : (2*r*U)^2-(D*V)^2=(2*s*U)^2-D^4 := by
      linear_combination 4*U^2*hr2-D^2*hfan
    have hVU : D*V < 2*r*U := by
      by_contra! h
      have hm := mul_nonneg (sub_nonneg.mpr h)
        (by positivity : 0 ≤ D*V + 2*r*U)
      nlinarith only [hm,he,hdS]
    have hh := mul_nonneg (sub_nonneg.mpr hDX) (sub_nonneg.mpr (le_of_not_ge hVr))
    have hstrict := mul_neg_of_pos_of_neg hX (sub_neg.mpr hVU)
    by_contra! hbad
    have hcontra := mul_nonneg hr.le (sub_nonneg.mpr hbad)
    have hsqr : r*(Sq X (-R) U V-D^2)=r*X*(D-2*U)+2*r*R*(V-r) := by
      linear_combination r*hsq
    nlinarith only [hh,hstrict,hcontra,hsqr]

end BlueP132BFrame

namespace BlueP132V1Assembly

theorem Geometry.cap_blue_common_pole_not_red_to_left_fan
    {A : Finset Plane} {D s t : ℝ} {z a b p q w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A) (hpa : dist p a = s) (hpb : dist p b = s)
    (hqa : dist q a ≤ s) (hqb : dist q b ≤ s) (hpq : dist p q = s)
    (hw : w ∈ redFan A D a b) : dist q w < D := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  have hm := mul_pos (sub_pos.mpr G.third_lt) (by linarith only [ht,G.third_lt] : 0 < s+t)
  have hwide : D^2 < 2*s^2 := by nlinarith only [hm,G.wide]
  obtain ⟨hpx,hpy,hheight⟩ := G.common_blue_anchor_coords F hp hpa hpb
  have hr : 0 < F.Y p := (by linarith only [F.height_ge,hD] : 0 < F.h).trans hheight
  have hcap := G.blue_to_common_anchor_in_cap F hp hpa hpb hqa hqb hpq
  have hwb := G.left_fan_dist_opposite_le_blue hodd hw
  obtain ⟨hwX,hwY,hwSq⟩ := G.redFan_left_coords F hw hwb
  have hnear : BlueP132BFrame.Sq (F.X q) (-(-F.Y q)) (D/2) (F.Y p) = s^2 := by
    rw [neg_neg,←hpx,F.metric q p,dist_comm q p,hpq]
  have hfar : BlueP132BFrame.Sq (F.X w) (F.Y w) D 0 ≤ s^2 := by
    simpa only [F.Xb,F.Yb] using
      (F.metric w b).trans_le (BlueP132BFrame.sq_le_of_dist_le hwb)
  have he := BlueP132BFrame.cap_blue_to_pole_not_long_to_fan
    hD hs G.blue_lt hwide hr (neg_pos.mpr hcap) hpy hnear hwSq hwX hwY hfar
  rw [neg_neg,F.metric q w] at he
  by_contra! h
  have hprod := mul_nonneg (sub_nonneg.mpr h) (by linarith only [hD,h] : 0 ≤ dist q w+D)
  nlinarith only [he,hprod]

end BlueP132V1Assembly

#print axioms BlueP132BFrame.cap_blue_to_pole_not_long_to_fan
#print axioms BlueP132V1Assembly.Geometry.cap_blue_common_pole_not_red_to_left_fan
namespace BlueP132V1Assembly

theorem Geometry.right_fan_above_anchor_line
    {A : Finset Plane} {D s t : ℝ} {z a b w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hw : w ∈ redFan A D b a) : 0 < F.Y w := by
  obtain ⟨hw,hne,hd⟩ := Finset.mem_filter.mp hw
  by_contra! hY
  have hb : F.Y b ≤ 0 := by rw [F.Yb]
  rcases G.cap_diameter_ordered F G.b_mem hw hb hY hd with h | h
  · have hh := G.ab
    rw [h.1,dist_self] at hh
    exact (positive_radius G.diam_mem).ne' hh.symm
  · exact hne h.2

theorem Geometry.cap_blue_to_a_forces_red_to_right_fan
    {A : Finset Plane} {D s t : ℝ} {z a b q w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hq : q ∈ A) (hcap : F.Y q ≤ 0) (hqa : dist q a = s)
    (hw : w ∈ redFan A D b a) : dist q w = D := by
  have hwY := G.right_fan_above_anchor_line F hw
  obtain ⟨hwA,_,hd⟩ := Finset.mem_filter.mp hw
  have qsq : (F.X q)^2+(F.Y q)^2=s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xa,F.Ya,hqa] using F.metric q a
  have wsq : (F.X w-D)^2+(F.Y w)^2=D^2 := by
    simpa [BlueP132BFrame.Sq,F.Xb,F.Yb,dist_comm w b,hd] using F.metric w b
  have hXq : F.X q < D := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (by linarith only [positive_radius G.diam_mem,hh] : 0 ≤ F.X q+D)
    have hs := positive_radius G.blue_mem
    have hDs := mul_pos (sub_pos.mpr G.blue_lt)
      (by linarith only [G.blue_lt,hs] : 0 < D+s)
    nlinarith only [qsq,hm,hDs,sq_nonneg (F.Y q)]
  have hXw : 0 < F.X w := by
    by_contra! hh
    have hm := mul_nonneg (neg_nonneg.mpr hh)
      (by linarith only [positive_radius G.diam_mem,hh] : 0 ≤ (D-F.X w)+D)
    nlinarith only [wsq,hm,sq_pos_of_pos hwY]
  have hLong : s < dist q w := by
    by_contra! hh
    have hsq := BlueP132BFrame.sq_le_of_dist_le hh
    have hpos := mul_pos (sub_pos.mpr hXq) hXw
    have hneg := mul_nonpos_of_nonpos_of_nonneg hcap hwY.le
    have hM := F.metric q w
    unfold BlueP132BFrame.Sq at hM
    nlinarith only [qsq,wsq,hsq,hpos,hneg,hM]
  have hn : q ≠ w := by
    intro he
    rw [he] at hcap
    exact (not_le_of_gt hwY) hcap
  by_contra hd'
  exact (not_lt_of_ge (G.non_diameter_dist_le_blue hq hwA hn hd')) hLong

theorem Geometry.cap_blue_common_pole_not_red_to_right_fan
    {A : Finset Plane} {D s t : ℝ} {z a b p q w : Plane}
    (G : Geometry A D s t z a b)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A) (hpa : dist p a = s) (hpb : dist p b = s)
    (hqa : dist q a ≤ s) (hqb : dist q b ≤ s) (hpq : dist p q = s)
    (hw : w ∈ redFan A D b a) : dist q w < D := by
  let H := G.swap_anchors
  let F := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
  exact H.cap_blue_common_pole_not_red_to_left_fan F hodd hp hpb hpa hqb hqa hpq hw

theorem Geometry.common_pole_and_a_cannot_both_be_blue_to_cap
    {A : Finset Plane} {D s t : ℝ} {z a b p q w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A) (hq : q ∈ A) (hpa : dist p a = s) (hpb : dist p b = s)
    (hqa : dist q a = s) (hqb : dist q b ≤ s) (hpq : dist p q = s)
    (hw : w ∈ redFan A D b a) : False := by
  have hcap := G.blue_to_common_anchor_in_cap F hp hpa hpb hqa.le hqb hpq
  have hred := G.cap_blue_to_a_forces_red_to_right_fan F hq hcap.le hqa hw
  exact (ne_of_lt (G.cap_blue_common_pole_not_red_to_right_fan hodd hp hpa hpb hqa.le hqb hpq hw)) hred

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.cap_blue_to_a_forces_red_to_right_fan
#print axioms BlueP132V1Assembly.Geometry.common_pole_and_a_cannot_both_be_blue_to_cap
namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.left_fan_no_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hUn : (redFan A D a b).Nonempty) (hV : redFan A D b a = ∅)
    (hC : commonBlue A s a b = ∅) :
    (blueUp A s).card ≤ A.card := by
  classical
  let U := redFan A D a b
  let K : Finset Plane := {a,b}
  let T := anchorCore A D s a b
  have hT : T = K ∪ U := by simp [T,K,U,anchorCore,hV,hC]
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (fun w => dist w b) hUn
  obtain ⟨x₂,hx₂,hmax₂,hx₂If⟩ : ∃ x₂ ∈ U,
      (∀ w ∈ U.erase x, dist w b ≤ dist x₂ b) ∧
      ((U.erase x).Nonempty → x₂ ∈ U.erase x) := by
    by_cases h : (U.erase x).Nonempty
    · obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image (U.erase x) (fun w => dist w b) h
      exact ⟨v,Finset.mem_of_mem_erase hv,hvmax,fun _ => hv⟩
    · refine ⟨x,hx,?_,fun he => (h he).elim⟩
      intro w hw
      exact (h ⟨w,hw⟩).elim
  let F := BlueP132BFrame.make z a b D t (positive_radius G.diam_mem) G.za G.zb G.ab G.wide
  let W : Finset Plane := {x,x₂}
  let P : Finset (Finset Plane) := (K.product W).image (fun p => {p.1,p.2})
  have hD := positive_radius G.diam_mem
  have hba : dist b a = D := (dist_comm b a).trans G.ab
  have hab : a ≠ b := fun h => (ne_of_gt hD) (by simpa [h] using G.ab.symm)
  have hnon (w : Plane) (hw : w ∈ U) : w ≠ a ∧ w ≠ b := by
    obtain ⟨_,hwb,haw⟩ := Finset.mem_filter.mp hw
    refine ⟨?_,hwb⟩
    intro h
    exact (ne_of_gt hD) (by simpa [h] using haw.symm)
  have hK : K.card = 2 := by simp [K,hab]
  have hdis : Disjoint K U := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    change w ∈ ({a,b} : Finset Plane) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    exact hw.elim (hnon w he).1 (hnon w he).2
  have hcard : T.card = 2+U.card := by rw [hT,Finset.card_union_of_disjoint hdis,hK]
  have hW : W ⊆ U := by
    intro w hw
    change w ∈ ({x,x₂} : Finset Plane) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    exact hw.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hx₂)
  have hW2 : W.card ≤ 2 := by
    dsimp [W]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hPc : P.card ≤ T.card := by
    have he : P.card ≤ K.card * W.card := by
      exact (Finset.card_image_le (s:=K.product W)
        (f:=fun p : Plane × Plane => ({p.1,p.2} : Finset Plane))).trans
        (Finset.card_product K W).le
    rw [hK] at he
    have hWU := Finset.card_le_card hW
    omega
  have hinner : (innerUp A T s).card ≤ 1 := by
    have hb := innerUp_card_le_permitted_pairs (A:=A) (T:=T) (s:=s) ({({b,x} : Finset Plane)} : Finset (Finset Plane)) ?_
    · simpa using hb
    · intro u hu v hv hune hd
      rw [hT,Finset.mem_union] at hu hv
      have hop (w : Plane) (hw : w ∈ U) (hwb : dist w b = s) : w = x := by
        have h1 := hmax w hw
        have h2 := G.left_fan_dist_opposite_le_blue hodd hx
        rw [hwb] at h1
        exact G.left_fan_blue_opposite_unique hodd hw hx hwb (le_antisymm h2 h1)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu hv
        rcases hu with h | h <;> rcases hv with h' | h'
        · exact (hune (h.trans h'.symm)).elim
        · rw [h,h',G.ab] at hd
          exact ((ne_of_lt G.blue_lt) hd.symm).elim
        · rw [h,h',hba] at hd
          exact ((ne_of_lt G.blue_lt) hd.symm).elim
        · exact (hune (h.trans h'.symm)).elim
      · obtain ⟨_,_,hav⟩ := Finset.mem_filter.mp hv
        simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with h | h
        · rw [h,hav] at hd
          exact ((ne_of_lt G.blue_lt) hd.symm).elim
        · have hxv := hop v hv ((dist_comm v b).trans (h ▸ hd))
          simp [h,hxv]
      · obtain ⟨_,_,hau⟩ := Finset.mem_filter.mp hu
        simp only [K,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with h | h
        · rw [h,dist_comm u a,hau] at hd
          exact ((ne_of_lt G.blue_lt) hd.symm).elim
        · have hxu := hop u hu (h ▸ hd)
          simp [h,hxu,Finset.pair_comm]
      · exact (ne_of_lt (G.redFan_left_pair_short F hu hv
          (G.left_fan_dist_opposite_le_blue hodd hu) (G.left_fan_dist_opposite_le_blue hodd hv)) hd).elim
  apply G.forest_anchor_budget_suffices P
  · intro q hq u hu v hv huv
    obtain ⟨hu,huD⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hvD⟩ := Finset.mem_filter.mp hv
    have hq' := (Finset.mem_sdiff.mp hq).1
    obtain ⟨hna,hnb,_,_⟩ := Geometry.outside_not_in_anchorCore hq
    have hqb : dist q b ≠ D := by
      intro h
      have hy : q ∈ redFan A D b a :=
        Finset.mem_filter.mpr ⟨hq',hna,(dist_comm b q).trans h⟩
      rw [hV] at hy
      exact Finset.notMem_empty _ hy
    have receive (w : Plane) (hw : w ∈ U) (hd : dist q w = s) :
        w = x ∨ (dist q x = D ∧ w ≠ x ∧ w = x₂) := by
      rcases G.left_fan_blue_contact_extreme_or_runnerup F hodd hq' hna hnb hqb hw hx hmax hd with h | h
      · exact Or.inl h
      · obtain ⟨hr,hn,hm⟩ := h
        have hxe : x₂ ∈ U.erase x := hx₂If ⟨w,Finset.mem_erase.mpr ⟨hn,hw⟩⟩
        have heq := le_antisymm (hmax₂ w (Finset.mem_erase.mpr ⟨hn,hw⟩)) (hm x₂ hxe)
        exact Or.inr ⟨hr,hn,G.left_fan_opposite_dist_unique hodd hw hx₂ heq⟩
    have receive_mem (w : Plane) (hw : w ∈ U) (hd : dist q w = s) : w ∈ W :=
      (receive w hw hd).elim (fun h => by simp [W,h]) (fun h => by simp [W,h.2.2])
    have receive_uniq (hu : u ∈ U) (hv : v ∈ U) : u = v := by
      rcases receive u hu huD with h | h <;> rcases receive v hv hvD with h' | h'
      · exact h.trans h'.symm
      · rw [h,h'.1] at huD
        exact ((ne_of_lt G.blue_lt) huD.symm).elim
      · rw [h',h.1] at hvD
        exact ((ne_of_lt G.blue_lt) hvD.symm).elim
      · exact h.2.2.trans h'.2.2.symm
    change u ∈ T at hu
    change v ∈ T at hv
    rw [hT,Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with h | h <;> rcases hv with h' | h'
      · exact (huv (h.trans h'.symm)).elim
      · exact (G.outside_no_double_anchor hq (h ▸ huD) (h' ▸ hvD)).elim
      · exact (G.outside_no_double_anchor hq (h' ▸ hvD) (h ▸ huD)).elim
      · exact (huv (h.trans h'.symm)).elim
    · exact Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_product.mpr ⟨hu,receive_mem v hv hvD⟩,rfl⟩
    · exact Finset.mem_image.mpr
        ⟨(v,u),Finset.mem_product.mpr ⟨hv,receive_mem u hu huD⟩,Finset.pair_comm v u⟩
    · exact (huv (receive_uniq hu hv)).elim
  · change (innerUp A T s).card + P.card ≤ T.card + 1
    omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_fan_no_common_budget
/- P132 cross two red fans: no-angle strict scalar monotonicity.
   Append after BlueP132BFrame; new offline Lean draft. -/
namespace BlueP132BFrame

/-- On the upper D-circle with X>D/2, the slope to a is <√3
    while the slope to b is >√3. -/
theorem wide_fan_slopes {D K X Y : ℝ}
    (hD : 0<D) (hK : 0<K) (hK2 : K^2=3)
    (hX : D/2<X) (hY : 0<Y) (hC : X^2+Y^2=D^2) :
    X<D ∧ Y<K*X ∧ K*(D-X)<Y := by
  have hx0 : 0<X := by linarith only [hD,hX]
  have hxD : X<D := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0≤X+D by linarith only [hx0,hD])
    nlinarith only [hC,hm,sq_pos_of_pos hY]
  have hs := mul_pos (show 0<2*X-D by linarith only [hX])
    (show 0<2*X+D by linarith only [hx0,hD])
  have hkX : (K*X)^2 = 3*X^2 := by linear_combination X^2*hK2
  have h1 : Y<K*X := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤Y+K*X by linarith only [hY,mul_pos hK hx0])
    nlinarith only [hC,hs,hkX,hm]
  have hkDX : (K*(D-X))^2=3*(D-X)^2 := by linear_combination (D-X)^2*hK2
  have h2 : K*(D-X)<Y := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤K*(D-X)+Y by linarith only [hY,mul_pos hK (sub_pos.mpr hxD)])
    have hh := mul_pos (sub_pos.mpr hxD) (show 0<4*X-2*D by linarith only [hX])
    nlinarith only [hC,hkDX,hm,hh]
  exact ⟨hxD,h1,h2⟩

/-- Increasing aperture means decreasing x on the left fan.
    The squared distance to a fixed right-fan leaf strictly decreases. -/
theorem cross_fan_monotone_left_sq
    {D K X₁ Y₁ X₂ Y₂ X Y : ℝ}
    (hD : 0<D) (hK : 0<K) (hK2 : K^2=3)
    (hX₁ : D/2<X₁) (hX₂ : D/2<X₂) (hX : D/2<X)
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hY : 0<Y)
    (hC₁ : X₁^2+Y₁^2=D^2) (hC₂ : X₂^2+Y₂^2=D^2) (hC : X^2+Y^2=D^2)
    (hord : X₂<X₁) :
    Sq X₂ Y₂ (D-X) Y < Sq X₁ Y₁ (D-X) Y := by
  obtain ⟨_,hy₁,_⟩ := wide_fan_slopes hD hK hK2 hX₁ hY₁ hC₁
  obtain ⟨_,hy₂,_⟩ := wide_fan_slopes hD hK hK2 hX₂ hY₂ hC₂
  obtain ⟨hxD,_,hy⟩ := wide_fan_slopes hD hK hK2 hX hY hC
  have hxsum : 0<X₁+X₂ := by linarith only [hD,hX₁,hX₂]
  have hxgap : 0<X₁-X₂ := sub_pos.mpr hord
  have hyord : Y₁<Y₂ := by
    by_contra! hbad
    have hmx := mul_pos hxgap hxsum
    have hmy := mul_nonneg (sub_nonneg.mpr hbad)
      (show 0≤Y₁+Y₂ by linarith only [hY₁,hY₂])
    nlinarith only [hC₁,hC₂,hmx,hmy]
  have hygap : 0<Y₂-Y₁ := sub_pos.mpr hyord
  have hEq : (X₁-X₂)*(X₁+X₂)=(Y₂-Y₁)*(Y₂+Y₁) := by
    linear_combination hC₁-hC₂
  have hxcomp : X₁-X₂<K*(Y₂-Y₁) := by
    have hycomp : Y₂+Y₁<K*(X₁+X₂) := by nlinarith only [hy₁,hy₂]
    have hm := mul_lt_mul_of_pos_left hycomp hygap
    by_contra! hn
    have hn' := mul_le_mul_of_nonneg_right hn hxsum.le
    nlinarith only [hEq,hm,hn']
  have h₁ := mul_lt_mul_of_pos_right hxcomp (sub_pos.mpr hxD)
  have h₂ := mul_lt_mul_of_pos_right hy hygap
  unfold Sq
  nlinarith only [hC₁,hC₂,h₁,h₂]

end BlueP132BFrame
/- P132 cross-fan count uses the checked left fan/cap/no-odd structural
   lemmas and the new scalar cross_fan_monotone_left_sq. Offline draft.
   Append after all of those in the same Lean file. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (AnchorFrame Sq)

private theorem short_of_nonred_fan_pair
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hp : p∈A) (hq : q∈A) (hne : p≠q)
    (hn : dist p q≠D) : dist p q≤s := by
  have hm : dist p q∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,rfl⟩
  exact G.blue_max _ hm (lt_of_le_of_ne (G.pair_dist_le_diameter hp hq) hn)

private theorem red_endpoints_ne
    {A : Finset Plane} {D s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b) (hr : dist p q=D) : p≠q := by
  intro h
  rw [h,dist_self] at hr
  exact (ne_of_gt (positive_radius G.diam_mem)) hr.symm

theorem Geometry.left_fan_to_opposite_short
    {A : Finset Plane} {D s t : ℝ} {z a b u : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬HasOddRedCycle A D)
    (hu : u∈redFan A D a b) : dist u b≤s := by
  have H := G.red_fans_disjoint_of_no_odd hodd
  obtain ⟨hum,hub,hau⟩ := Finset.mem_filter.mp hu
  apply short_of_nonred_fan_pair G hum G.b_mem hub
  intro hur
  have hua : u≠a := (red_endpoints_ne G hau).symm
  exact Finset.disjoint_left.mp H hu
    (Finset.mem_filter.mpr ⟨hum,hua,(dist_comm b u).trans hur⟩)

theorem Geometry.right_fan_to_opposite_short
    {A : Finset Plane} {D s t : ℝ} {z a b v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬HasOddRedCycle A D)
    (hv : v∈redFan A D b a) : dist v a≤s := by
  have H := G.red_fans_disjoint_of_no_odd hodd
  obtain ⟨hvm,hva,hbv⟩ := Finset.mem_filter.mp hv
  apply short_of_nonred_fan_pair G hvm G.a_mem hva
  intro hvr
  have hvb : v≠b := (red_endpoints_ne G hbv).symm
  exact Finset.disjoint_left.mp H
    (Finset.mem_filter.mpr ⟨hvm,hvb,(dist_comm a v).trans hvr⟩) hv

theorem Geometry.cross_fans_short
    {A : Finset Plane} {D s t : ℝ} {z a b u v : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬HasOddRedCycle A D)
    (hu : u∈redFan A D a b) (hv : v∈redFan A D b a) : dist u v≤s := by
  have H := G.red_fans_disjoint_of_no_odd hodd
  have huv : u≠v := fun h => Finset.disjoint_left.mp H hu (by simpa only [h] using hv)
  obtain ⟨hum,hub,hau⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvm,hva,hbv⟩ := Finset.mem_filter.mp hv
  apply short_of_nonred_fan_pair G hum hvm huv
  intro huv'
  exact G.two_red_children_cannot_share_outside_red G.a_mem hvm hum G.b_mem
    hva.symm hub hau G.ab ((dist_comm v u).trans huv') ((dist_comm v b).trans hbv)

theorem Geometry.left_fan_wide_coords
    {A : Finset Plane} {D s t : ℝ} {z a b u : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hu : u∈redFan A D a b) (hub : dist u b≤s) :
    D/2<F.X u ∧ 0<F.Y u ∧ (F.X u)^2+(F.Y u)^2=D^2 := by
  obtain ⟨_,hY,hc⟩ := G.redFan_left_coords F hu hub
  have hb : (F.X u-D)^2+(F.Y u)^2≤s^2 := by
    simpa [Sq,F.Xb,F.Yb] using
      (F.metric u b).trans_le (BlueP132BFrame.sq_le_of_dist_le hub)
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have hD2 : s^2<D^2 := by
    nlinarith only [mul_pos (sub_pos.mpr G.blue_lt) (show 0<D+s by linarith only [hD,hs])]
  refine ⟨?_,hY,hc⟩
  by_contra! h
  have he := mul_nonneg hD.le (sub_nonneg.mpr h)
  nlinarith only [hc,hb,hD2,he]

theorem Geometry.right_fan_wide_coords
    {A : Finset Plane} {D s t : ℝ} {z a b v : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hv : v∈redFan A D b a) (hva' : dist v a≤s) :
    D/2<D-F.X v ∧ 0<F.Y v ∧ (D-F.X v)^2+(F.Y v)^2=D^2 := by
  obtain ⟨hvm,hva,hbv⟩ := Finset.mem_filter.mp hv
  have hD := positive_radius G.diam_mem
  have hY : 0<F.Y v := by
    by_contra! hy
    have hyb : F.Y b≤0 := by rw [F.Yb]
    rcases G.cap_diameter_ordered F G.b_mem hvm hyb hy hbv with h | h
    · exact (red_endpoints_ne G G.ab) h.1.symm
    · exact hva h.2
  have hc : (D-F.X v)^2+(F.Y v)^2=D^2 := by
    simpa [Sq,F.Xb,F.Yb,hbv] using F.metric b v
  have ha : (F.X v)^2+(F.Y v)^2≤s^2 := by
    simpa [Sq,F.Xa,F.Ya] using
      (F.metric v a).trans_le (BlueP132BFrame.sq_le_of_dist_le hva')
  have hs := positive_radius G.blue_mem
  have hD2 : s^2<D^2 := by
    nlinarith only [mul_pos (sub_pos.mpr G.blue_lt) (show 0<D+s by linarith only [hD,hs])]
  refine ⟨?_,hY,hc⟩
  by_contra! h
  have he := mul_nonneg hD.le (sub_nonneg.mpr h)
  nlinarith only [hc,ha,hD2,he]

private theorem p132fan_sqrt3 : 0<Real.sqrt 3 ∧ (Real.sqrt 3)^2=3 :=
  ⟨Real.sqrt_pos.2 (by norm_num),Real.sq_sqrt (by norm_num)⟩

private theorem dist_lt_of_sq_lt (p q x y : Plane)
    (h : dist p q ^ 2<dist x y ^ 2) : dist p q<dist x y := by
  by_contra! hh
  have h0 : 0≤dist p q+dist x y := add_nonneg dist_nonneg dist_nonneg
  have hm := mul_nonneg (sub_nonneg.mpr hh) h0
  nlinarith only [hm,h]

theorem Geometry.cross_fan_left_strict
    {A : Finset Plane} {D s t : ℝ} {z a b u u' v : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬HasOddRedCycle A D)
    (hu : u∈redFan A D a b) (hu' : u'∈redFan A D a b) (hv : v∈redFan A D b a)
    (hX : F.X u'<F.X u) : dist u' v<dist u v := by
  obtain ⟨hXu,hYu,hCu⟩ := G.left_fan_wide_coords F hu (G.left_fan_to_opposite_short hodd hu)
  obtain ⟨hXu',hYu',hCu'⟩ := G.left_fan_wide_coords F hu' (G.left_fan_to_opposite_short hodd hu')
  obtain ⟨hXv,hYv,hCv⟩ := G.right_fan_wide_coords F hv (G.right_fan_to_opposite_short hodd hv)
  have h := BlueP132BFrame.cross_fan_monotone_left_sq
    (positive_radius G.diam_mem) p132fan_sqrt3.1 p132fan_sqrt3.2
    hXu hXu' hXv hYu hYu' hYv hCu hCu' hCv hX
  have he : D-(D-F.X v)=F.X v := by ring
  rw [he,F.metric u' v,F.metric u v] at h
  exact dist_lt_of_sq_lt u' v u v h

theorem Geometry.cross_fan_right_strict
    {A : Finset Plane} {D s t : ℝ} {z a b u v v' : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬HasOddRedCycle A D)
    (hu : u∈redFan A D a b) (hv : v∈redFan A D b a) (hv' : v'∈redFan A D b a)
    (hX : F.X v<F.X v') : dist u v'<dist u v := by
  obtain ⟨hXu,hYu,hCu⟩ := G.left_fan_wide_coords F hu (G.left_fan_to_opposite_short hodd hu)
  obtain ⟨hXv,hYv,hCv⟩ := G.right_fan_wide_coords F hv (G.right_fan_to_opposite_short hodd hv)
  obtain ⟨hXv',hYv',hCv'⟩ := G.right_fan_wide_coords F hv' (G.right_fan_to_opposite_short hodd hv')
  have h := BlueP132BFrame.cross_fan_monotone_left_sq
    (positive_radius G.diam_mem) p132fan_sqrt3.1 p132fan_sqrt3.2
    hXv hXv' hXu hYv hYv' hYu hCv hCv' hCu (show D-F.X v'<D-F.X v by linarith only [hX])
  have refl (w : Plane) :
      Sq (D-F.X w) (F.Y w) (D-F.X u) (F.Y u)=dist u w ^ 2 := by
    rw [← F.metric u w]
    unfold Sq
    ring
  rw [refl v',refl v] at h
  exact dist_lt_of_sq_lt u v' u v h

private theorem eq_of_shared_x_on_positive_fan
    {z a b p q : Plane} {D t C : ℝ}
    (F : AnchorFrame z a b D t) (hx : F.X p=F.X q)
    (hy : 0<F.Y p) (hy' : 0<F.Y q)
    (ha : (F.X p-C)^2+(F.Y p)^2=D^2)
    (hb : (F.X q-C)^2+(F.Y q)^2=D^2) : p=q := by
  have hsum : 0<F.Y p+F.Y q := by linarith only [hy,hy']
  rw [hx] at ha
  have hm : (F.Y p-F.Y q)*(F.Y p+F.Y q)=0 := by nlinarith only [ha,hb]
  have hey : F.Y p=F.Y q := sub_eq_zero.mp
    ((mul_eq_zero.mp hm).resolve_right (ne_of_gt hsum))
  have he : dist p q ^ 2=0 := by simpa [Sq,hx,hey] using (F.metric p q).symm
  have hz : dist p q*dist p q=0 := by simpa only [pow_two] using he
  exact dist_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

/-- Two cross-fan blue edges have identical endpoints, in common
    left-first orientation. This is the precise at-most-one fact. -/
theorem Geometry.cross_fan_blue_unique
    {A : Finset Plane} {D s t : ℝ} {z a b u u' v v' : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬HasOddRedCycle A D)
    (hu : u∈redFan A D a b) (hu' : u'∈redFan A D a b)
    (hv : v∈redFan A D b a) (hv' : v'∈redFan A D b a)
    (hb : dist u v=s) (hb' : dist u' v'=s) : u=u' ∧ v=v' := by
  have hx : F.X u=F.X u' := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hm := G.cross_fan_left_strict F hodd hu' hu hv hl
      rw [hb] at hm
      exact (not_lt_of_ge (G.cross_fans_short hodd hu' hv)) hm
    · have hm := G.cross_fan_left_strict F hodd hu hu' hv' hl
      rw [hb'] at hm
      exact (not_lt_of_ge (G.cross_fans_short hodd hu hv')) hm
  obtain ⟨_,hYu,hCu⟩ := G.left_fan_wide_coords F hu (G.left_fan_to_opposite_short hodd hu)
  obtain ⟨_,hYu',hCu'⟩ := G.left_fan_wide_coords F hu' (G.left_fan_to_opposite_short hodd hu')
  have hU : u=u' := eq_of_shared_x_on_positive_fan (C:=0) F hx hYu hYu'
    (by simpa only [sub_zero] using hCu) (by simpa only [sub_zero] using hCu')
  subst u'
  have hx' : F.X v=F.X v' := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hm := G.cross_fan_right_strict F hodd hu hv hv' hl
      rw [hb',hb] at hm
      exact lt_irrefl _ hm
    · have hm := G.cross_fan_right_strict F hodd hu hv' hv hl
      rw [hb,hb'] at hm
      exact lt_irrefl _ hm
  obtain ⟨_,hYv,hCv⟩ := G.right_fan_wide_coords F hv (G.right_fan_to_opposite_short hodd hv)
  obtain ⟨_,hYv',hCv'⟩ := G.right_fan_wide_coords F hv' (G.right_fan_to_opposite_short hodd hv')
  exact ⟨rfl,eq_of_shared_x_on_positive_fan (C:=D) F hx' hYv hYv'
    (by nlinarith only [hCv]) (by nlinarith only [hCv'])⟩

theorem Geometry.cross_fan_blue_card_le_one
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬HasOddRedCycle A D) :
    (((redFan A D a b).product (redFan A D b a)).filter
      (fun p => dist p.1 p.2=s)).card≤1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  obtain ⟨hp0,hp1⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq0,hq1⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpu,hpv⟩ := Finset.mem_product.mp hp0
  obtain ⟨hqu,hqv⟩ := Finset.mem_product.mp hq0
  obtain ⟨hu,hv⟩ := G.cross_fan_blue_unique F hodd hpu hqu hpv hqv hp1 hq1
  exact Prod.ext hu hv

end BlueP132V1Assembly
namespace BlueP132V1Assembly
open scoped Classical

noncomputable def leftAnchorBlue (A : Finset Plane) (D s : ℝ) (a b : Plane) :
    Finset Plane := (redFan A D a b).filter (fun u => dist u b = s)

noncomputable def fanCrossBlue (A : Finset Plane) (D s : ℝ) (a b : Plane) :
    Finset Pairs := ((redFan A D a b).product (redFan A D b a)).filter
      (fun p => dist p.1 p.2 = s)

theorem Geometry.leftAnchorBlue_card_le_one
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D) :
    (leftAnchorBlue A D s a b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,hub⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,hvb⟩ := Finset.mem_filter.mp hv
  exact G.left_fan_blue_opposite_unique hodd hu hv hub hvb

theorem Geometry.anchor_core_internal_budget
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) :
    (innerUp A (anchorCore A D s a b) s).card ≤
      (leftAnchorBlue A D s a b).card + (leftAnchorBlue A D s b a).card +
        (fanCrossBlue A D s a b).card + 2*(commonBlue A s a b).card := by
  classical
  let U := redFan A D a b
  let V := redFan A D b a
  let C := commonBlue A s a b
  let T := anchorCore A D s a b
  let K : Finset Plane := {a,b}
  let L := leftAnchorBlue A D s a b
  let R := leftAnchorBlue A D s b a
  let X := fanCrossBlue A D s a b
  let P₁ : Finset (Finset Plane) := L.image (fun u => {b,u})
  let P₂ : Finset (Finset Plane) := R.image (fun v => {a,v})
  let P₃ : Finset (Finset Plane) := X.image (fun p => {p.1,p.2})
  let P₄ : Finset (Finset Plane) := (K.product C).image (fun p => {p.1,p.2})
  let P := ((P₁ ∪ P₂) ∪ P₃) ∪ P₄
  have hD := positive_radius G.diam_mem
  have hab : a ≠ b := fun hh => hD.ne' (by simpa [hh] using G.ab.symm)
  have hK : K.card = 2 := by simp [K,hab]
  have ih : (innerUp A T s).card ≤ P.card := by
    apply innerUp_card_le_permitted_pairs P
    intro u hu v hv huv hd
    have classify (p : Plane) (hp : p ∈ T) : (p = a ∨ p = b) ∨ p ∈ U ∨ p ∈ V ∨ p ∈ C := by
      simp only [T,anchorCore,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with ((h|h)|h)|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have swap_pair (p q : Plane) (h : ({q,p} : Finset Plane) ∈ P) :
        ({p,q} : Finset Plane) ∈ P := by simpa [Finset.pair_comm q p] using h
    have inP₁ (u : Plane) (hu : u ∈ U) (h : dist u b = s) : ({b,u} : Finset Plane) ∈ P := by
      simp only [P,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,h⟩,rfl⟩)))
    have inP₂ (v : Plane) (hv : v ∈ V) (h : dist v a = s) : ({a,v} : Finset Plane) ∈ P := by
      simp only [P,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,h⟩,rfl⟩)))
    have inP₃ (u v : Plane) (hu : u ∈ U) (hv : v ∈ V) (h : dist u v = s) :
        ({u,v} : Finset Plane) ∈ P := by
      simp only [P,Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,h⟩,rfl⟩))
    have inP₄ (p q : Plane) (hp : p = a ∨ p = b) (hq : q ∈ C) : ({p,q} : Finset Plane) ∈ P := by
      have h : p ∈ K := by simpa [K] using hp
      simp only [P,Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨h,hq⟩,rfl⟩)
    have sameK (u v : Plane) (hu : u = a ∨ u = b) (hv : v = a ∨ v = b)
        (hne : u ≠ v) (hd : dist u v = s) : False := by
      rcases hu with h|h <;> rcases hv with h'|h'
      · exact hne (h.trans h'.symm)
      · rw [h,h',G.ab] at hd
        exact (ne_of_lt G.blue_lt) hd.symm
      · rw [h,h',dist_comm b a,G.ab] at hd
        exact (ne_of_lt G.blue_lt) hd.symm
      · exact hne (h.trans h'.symm)
    have KtoU (p u : Plane) (hp : p = a ∨ p = b) (hu : u ∈ U) (hd : dist p u = s) :
        ({p,u} : Finset Plane) ∈ P := by
      rcases hp with h|h
      · have hre := (Finset.mem_filter.mp hu).2.2
        rw [h,hre] at hd
        exact ((ne_of_lt G.blue_lt) hd.symm).elim
      · subst p
        exact inP₁ u hu ((dist_comm u b).trans hd)
    have KtoV (p v : Plane) (hp : p = a ∨ p = b) (hv : v ∈ V) (hd : dist p v = s) :
        ({p,v} : Finset Plane) ∈ P := by
      rcases hp with h|h
      · subst p
        exact inP₂ v hv ((dist_comm v a).trans hd)
      · have hre := (Finset.mem_filter.mp hv).2.2
        rw [h,hre] at hd
        exact ((ne_of_lt G.blue_lt) hd.symm).elim
    have HC (p u : Plane) (hp : p ∈ C) (hu : u ∈ U) : dist p u ≠ s := by
      obtain ⟨_,hpa,hpb⟩ := Finset.mem_filter.mp hp
      exact G.common_anchor_not_blue_to_own_fan hpa hpb hu
    have HC' (p v : Plane) (hp : p ∈ C) (hv : v ∈ V) : dist p v ≠ s := by
      obtain ⟨_,hpa,hpb⟩ := Finset.mem_filter.mp hp
      exact G.swap_anchors.common_anchor_not_blue_to_own_fan hpb hpa hv
    rcases classify u hu with hu | hu | hu | hu
    · rcases classify v hv with hv | hv | hv | hv
      · exact (sameK u v hu hv huv hd).elim
      · exact KtoU u v hu hv hd
      · exact KtoV u v hu hv hd
      · exact inP₄ u v hu hv
    · rcases classify v hv with hv | hv | hv | hv
      · exact swap_pair u v (KtoU v u hv hu ((dist_comm v u).trans hd))
      · exact (ne_of_lt (G.redFan_left_pair_short F hu hv
          (G.left_fan_dist_opposite_le_blue hodd hu) (G.left_fan_dist_opposite_le_blue hodd hv)) hd).elim
      · exact inP₃ u v hu hv hd
      · exact ((HC v u hv hu) ((dist_comm v u).trans hd)).elim
    · rcases classify v hv with hv | hv | hv | hv
      · exact swap_pair u v (KtoV v u hv hu ((dist_comm v u).trans hd))
      · exact swap_pair u v (inP₃ v u hv hu ((dist_comm v u).trans hd))
      · let H := G.swap_anchors
        let F' := BlueP132BFrame.make z b a D t hD H.za H.zb H.ab H.wide
        exact (ne_of_lt (H.redFan_left_pair_short F' hu hv
          (H.left_fan_dist_opposite_le_blue hodd hu) (H.left_fan_dist_opposite_le_blue hodd hv)) hd).elim
      · exact ((HC' v u hv hu) ((dist_comm v u).trans hd)).elim
    · rcases classify v hv with hv | hv | hv | hv
      · exact swap_pair u v (inP₄ v u hv hu)
      · exact ((HC u v hu hv) hd).elim
      · exact ((HC' u v hu hv) hd).elim
      · exact (huv (Finset.card_le_one.mp G.commonBlue_card_le_one u hu v hv)).elim
  have h₁ : P₁.card ≤ L.card := Finset.card_image_le
  have h₂ : P₂.card ≤ R.card := Finset.card_image_le
  have h₃ : P₃.card ≤ X.card := Finset.card_image_le
  have h₄ : P₄.card ≤ 2*C.card := by
    rw [← hK]
    exact Finset.card_image_le.trans (Finset.card_product K C).le
  have hm₁ := Finset.card_union_le P₁ P₂
  have hm₂ := Finset.card_union_le (P₁ ∪ P₂) P₃
  have hm₃ := Finset.card_union_le ((P₁ ∪ P₂) ∪ P₃) P₄
  change (innerUp A T s).card ≤ L.card+R.card+X.card+2*C.card
  change (((P₁ ∪ P₂) ∪ P₃) ∪ P₄).card ≤ _ at hm₃
  change (innerUp A T s).card ≤ (((P₁ ∪ P₂) ∪ P₃) ∪ P₄).card at ih
  omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.anchor_core_internal_budget

#print axioms BlueP132V1Assembly.Geometry.cross_fan_blue_card_le_one

/- P132 odd red ring: actual permitted red comparisons imply blue
   ring-ring step ±3. Offline Lean draft against P132BKernel.
   No duplicate finite parity theorem; calls BlueP132RingSteps.
   The uncut-path sign theorem can also be reused for pendants. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side Opposite diam_pair_strict_sides long_pair_crosses_anchor_diameter)

def ringPoint {n : ℕ} (hn : 0<n) (v : Fin n → Plane) (k : ℕ) : Plane :=
  v ⟨k%n,Nat.mod_lt _ hn⟩

theorem ringPoint_inj_in_range
    {n : ℕ} (hn : 0<n) {v : Fin n → Plane} (hinj : Function.Injective v)
    {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) :
    ringPoint hn v i≠ringPoint hn v j := by
  intro h
  have he := congrArg Fin.val (hinj h)
  change i%n=j%n at he
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
  exact hne he

theorem ringPoint_red_next
    {n : ℕ} (hn : 0<n) {v : Fin n → Plane} {D : ℝ}
    (hred : ∀ i,dist (v i) (v (fnext i))=D) (k : ℕ) (hk : k<n) :
    dist (ringPoint hn v k) (ringPoint hn v (k+1))=D := by
  have hf : fnext (⟨k%n,Nat.mod_lt _ hn⟩ : Fin n)=
      ⟨(k+1)%n,Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    change (k%n+1)%n=(k+1)%n
    rw [Nat.mod_eq_of_lt hk]
  simpa only [ringPoint,hf] using hred (⟨k%n,Nat.mod_lt _ hn⟩ : Fin n)

theorem ringPoint_wrap
    {n : ℕ} (hn : 0<n) (v : Fin n → Plane) :
    ringPoint hn v n=ringPoint hn v 0 := by
  simp only [ringPoint,Nat.mod_self,Nat.zero_mod]

/-- An uncut red path flips the side of a fixed disjoint red chord at
    every step. In particular opposite endpoint signs force odd length. -/
theorem uncut_red_path_odd_of_opposite
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    (a b : Plane) (ha : a∈A) (hb : b∈A) (habne : a≠b) (hab : dist a b=D)
    (w : ℕ → Plane) (len : ℕ) (hw : ∀ i≤len,w i∈A)
    (hne : ∀ i≤len,w i≠a ∧ w i≠b)
    (hred : ∀ i<len,dist (w i) (w (i+1))=D)
    (hOpp : Opposite a b (w 0) (w len)) :
    len%2=1 := by
  let P (i : ℕ) : Prop := 0<side a b (w i)
  have flip (i : ℕ) (hi : i<len) : P (i+1) ↔ ¬P i := by
    have hm := diam_pair_strict_sides a b (w i) (w (i+1)) D habne
      (hne i (by omega)).1 (hne i (by omega)).2
      (hne (i+1) (by omega)).1 (hne (i+1) (by omega)).2
      hab (hred i hi)
      (hdiam _ (hw i (by omega)) _ ha) (hdiam _ (hw i (by omega)) _ hb)
      (hdiam _ (hw (i+1) (by omega)) _ ha) (hdiam _ (hw (i+1) (by omega)) _ hb)
    change (0<side a b (w (i+1))) ↔ ¬(0<side a b (w i))
    rcases hm with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact ⟨fun h => ((not_lt_of_ge hq.le) h).elim,fun h => (h hp).elim⟩
    · exact ⟨fun _ => not_lt_of_ge hp.le,fun _ => hq⟩
  have alt : ∀ i≤len, P i ↔ (if i%2=0 then P 0 else ¬P 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hf := flip i (by omega)
      have hp := ih (by omega)
      by_cases he : i%2=0
      · have ho : i.succ%2≠0 := by omega
        simp only [if_pos he] at hp
        rw [if_neg ho]
        exact hf.trans (not_congr hp)
      · have ho : i.succ%2=0 := by omega
        simp only [if_neg he] at hp
        rw [if_pos ho]
        exact hf.trans ((not_congr hp).trans not_not)
  by_contra hh
  have he : len%2=0 := by omega
  have same := alt len le_rfl
  rw [if_pos he] at same
  change (0<side a b (w len)) ↔ (0<side a b (w 0)) at same
  rcases hOpp with ⟨h0,hL⟩ | ⟨h0,hL⟩
  · exact (not_lt_of_ge hL.le) (same.mpr h0)
  · exact (not_lt_of_ge h0.le) (same.mp hL)

/-- Nonconsecutive ring points, written in ordinary sorted indices.
    Both directed gaps must be at least two. -/
theorem Geometry.ring_points_short_interior
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn : 0<n) (ho : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    {i j : ℕ} (hi : i<n) (hj : j<n) (h1 : i+1<j) (h2 : j+1<n+i) :
    dist (ringPoint hn v i) (ringPoint hn v j)≤s := by
  let I : Fin n := ⟨i,hi⟩
  let J : Fin n := ⟨j,hj⟩
  have hptI : ringPoint hn v i=v I := by
    simp only [ringPoint,I,Nat.mod_eq_of_lt hi]
  have hptJ : ringPoint hn v j=v J := by
    simp only [ringPoint,J,Nat.mod_eq_of_lt hj]
  rw [hptI,hptJ]
  have hIJ : I≠J := by
    intro hh
    have he := congrArg Fin.val hh
    change i=j at he
    omega
  have hp := hmem I
  have hq := hmem J
  have hdist : dist (v I) (v J)∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr ⟨(v I,v J),Finset.mem_offDiag.mpr
      ⟨hp,hq,fun hh => hIJ (hinj hh)⟩,rfl⟩
  apply G.blue_max _ hdist
  apply lt_of_le_of_ne (G.pair_dist_le_diameter hp hq)
  intro h
  have Hop := odd_red_ring_chord_is_neighbor A D
    (fun _ hp' _ hq' => G.pair_dist_le_diameter hp' hq') ho v hinj hmem hred I J hIJ h
  rcases Hop with H | H
  · have hh := congrArg Fin.val H
    change (i+1)%n=j at hh
    rw [Nat.mod_eq_of_lt (by omega : i+1<n)] at hh
    omega
  · have hh := congrArg Fin.val H
    change (j+1)%n=i at hh
    by_cases H : j+1<n
    · rw [Nat.mod_eq_of_lt H] at hh
      omega
    · have he : j+1=n := by omega
      rw [he,Nat.mod_self] at hh
      omega

/-- Ring--ring blue step conclusion for a ring numbered from its
    first blue endpoint (arbitrary endpoint rotation is separate). -/
theorem Geometry.ring_ring_blue_short_step
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (d : ℕ) (hd0 : 0<d) (hdn : d<n)
    (hBlue : dist (ringPoint (by omega : 0<n) v 0)
                  (ringPoint (by omega : 0<n) v d)=s) : d=3 ∨ n-d=3 := by
  have hn : 0<n := by omega
  have ht : 0≤t := by rw [←G.za]; exact dist_nonneg
  have hs : 0<s := ht.trans_lt G.third_lt
  let pt := ringPoint hn v
  change dist (pt 0) (pt d)=s at hBlue
  have ht : pt n=pt 0 := ringPoint_wrap hn v
  have member (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have short {i j : ℕ} (hi : i<n) (hj : j<n) (h1 : i+1<j) (h2 : j+1<n+i) :
      dist (pt i) (pt j)≤s :=
    G.ring_points_short_interior hn hOdd hinj hmem hred hi hj h1 h2
  have hL : 2≤d := by
    by_contra! H
    have he : d=1 := by omega
    have h := step 0 hn
    rw [he] at hBlue
    exact (ne_of_lt G.blue_lt) (hBlue.symm.trans h)
  have hR : 2≤n-d := by
    by_contra! H
    have he : d+1=n := by omega
    have h := step d hdn
    rw [he,ht,dist_comm (pt d) (pt 0),hBlue] at h
    exact (ne_of_lt G.blue_lt) h
  have hMod : (d+(n-d))%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    omega
  have comp (e : ℕ) (he : e+1<n)
      (h0a : dist (pt 0) (pt e)≤s) (h0b : dist (pt 0) (pt (e+1))≤s)
      (hda : dist (pt d) (pt e)≤s) (hdb : dist (pt d) (pt (e+1))≤s) :
      Opposite (pt e) (pt (e+1)) (pt 0) (pt d) :=
    long_pair_crosses_anchor_diameter (pt e) (pt (e+1)) (pt 0) (pt d) s D
      hs G.blue_lt (step e (by omega))
      h0a h0b hda hdb hBlue.ge
  apply BlueP132RingSteps.ring_ring_of_comparisons d (n-d) hL hR hMod
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    have hC := comp i (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
      (by rw [dist_comm]; exact short (by omega) hdn (by omega) (by omega))
      (by rw [dist_comm]; exact short (by omega) hdn (by omega) (by omega))
    let w (k : ℕ) := pt (d+k)
    have hEnd : w (n-d)=pt 0 := by
      dsimp only [w]
      rw [show d+(n-d)=n by omega,ht]
    have hStart : w 0=pt d := by dsimp only [w]; rw [Nat.add_zero]
    have hWC : Opposite (pt i) (pt (i+1)) (w 0) (w (n-d)) := by
      rw [hStart,hEnd]
      exact hC.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    refine uncut_red_path_odd_of_opposite A D
      (fun _ hp _ hq => G.pair_dist_le_diameter hp hq) _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step i (by omega))
      w (n-d) (fun k _ => member (d+k)) ?_ ?_ hWC
    · intro k hk
      dsimp only [w]
      by_cases h : d+k=n
      · rw [h,ht]
        exact ⟨distinct hn (by omega) (by omega),distinct hn (by omega) (by omega)⟩
      · exact ⟨distinct (by omega) (by omega) (by omega),
          distinct (by omega) (by omega) (by omega)⟩
    · intro k hk
      simpa only [w,Nat.add_assoc] using step (d+k) (by omega)
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    let e := d+i
    have hdi : d+2≤e := by dsimp only [e]; omega
    have hen : e+3≤n := by dsimp only [e]; omega
    have hC := comp e (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
      (short hdn (by omega) (by omega) (by omega))
      (short hdn (by omega) (by omega) (by omega))
    exact uncut_red_path_odd_of_opposite A D
      (fun _ hp _ hq => G.pair_dist_le_diameter hp hq) _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step e (by omega))
      pt d (fun k _ => member k)
      (fun _ hk => ⟨distinct (by omega) (by omega) (by omega),
        distinct (by omega) (by omega) (by omega)⟩)
      (fun k hk => step k (by omega)) hC

end BlueP132V1Assembly
/- Rotation for arbitrary starting endpoint of the ring. Offline.
   Append after the new ring-ring geometry and checked ringRotate. -/
namespace BlueP132V1Assembly
open scoped Classical

private theorem fnext_val_for_ring_bridge {n : ℕ} (i : Fin n) :
    (fnext i).val = if i.val+1<n then i.val+1 else 0 := by
  have hi := i.isLt
  change (i.val+1)%n=_
  by_cases h : i.val+1<n
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · have e : i.val+1=n := by omega
    rw [if_neg h,e,Nat.mod_self]

theorem ringRotate_keeps_fnext {n : ℕ} (a k : Fin n) :
    ringRotate a (fnext k)=fnext (ringRotate a k) := by
  have ha := a.isLt
  have hk := k.isLt
  by_cases h : k.val+1<n
  · refine ringRotate_step a k (fnext k) ?_
    rw [fnext_val_for_ring_bridge,if_pos h]
  · have hk0 : (fnext k).val=0 := by rw [fnext_val_for_ring_bridge,if_neg h]
    rw [ringRotate_zero a _ hk0]
    apply Fin.ext
    rw [fnext_val_for_ring_bridge,ringRotate_val]
    by_cases hA : a.val=0
    · rw [hA,zero_add,if_pos hk,if_neg h]
    · have hF : ¬a.val+k.val<n := by omega
      have hE : a.val+k.val-n+1=a.val := by omega
      rw [if_neg hF,hE,if_pos ha]

theorem Geometry.ring_ring_blue_step_from
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (i d : Fin n) (hd0 : 0<d.val) (hb : dist (v i) (v (ringRotate i d))=s) :
    d.val=3 ∨ n-d.val=3 := by
  have hn : 0<n := by omega
  let w (k : Fin n) := v (ringRotate i k)
  have hI : Function.Injective w := hinj.comp (ringRotate_injective i)
  have hM (k : Fin n) : w k∈A := hmem _
  have hR (k : Fin n) : dist (w k) (w (fnext k))=D := by
    dsimp only [w]
    rw [ringRotate_keeps_fnext]
    exact hred _
  have h0 : ringPoint hn w 0=v i := by
    unfold ringPoint
    dsimp only [w]
    rw [ringRotate_zero i _ (Nat.zero_mod n)]
  have hd : ringPoint hn w d.val=v (ringRotate i d) := by
    unfold ringPoint
    dsimp only [w]
    have he : (⟨d.val%n,Nat.mod_lt _ hn⟩ : Fin n)=d := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt d.isLt
    rw [he]
  exact G.ring_ring_blue_short_step hn3 hOdd hI hM hR d.val hd0 d.isLt
    (by rw [h0,hd]; exact hb)

end BlueP132V1Assembly

/- P132 odd ring, type-4 exterior double: nontrigonometric scalar core.
   Normalize omitted center A=0 and D=1.  B,C are its red neighbors,
   P,Q the corresponding onward red ring vertices.  The blue exterior
   point W lies in the nonnegative B,C cone; the coefficient comparison
   chooses the nearer of P,Q. Suggested imports Linarith, Ring,
   LinearCombination, FieldSimp. -/
namespace BlueP132TypeFour

def n2 (x y : ℝ) : ℝ := x^2+y^2
def dot (x y u v : ℝ) : ℝ := x*u+y*v
def sd (x y u v : ℝ) : ℝ := (x-u)^2+(y-v)^2

private theorem n2_nonneg (x y : ℝ) : 0≤n2 x y := add_nonneg (sq_nonneg x) (sq_nonneg y)
private theorem sd_nonneg (x y u v : ℝ) : 0≤sd x y u v :=
  add_nonneg (sq_nonneg (x-u)) (sq_nonneg (y-v))

theorem sd_expand (x y u v : ℝ) :
    sd x y u v=n2 x y+n2 u v-2*dot x y u v := by
  unfold sd n2 dot
  ring

/-- Sector between the bisector B+C and C. No orientation of P, angle,
    square root, or strict upper bound on |W| is needed. -/
theorem half_cone_contact_strict
    {L bx bY cx cy px py wx wy a b : ℝ}
    (hL : 0<L) (hL1 : L<1)
    (hB : n2 bx bY=1) (hC : n2 cx cy=1)
    (hPR : n2 px py≤L^2) (hPB : sd px py bx bY=1) (hPC : sd px py cx cy≤L^2)
    (ha : 0≤a) (hb : 0≤b) (hab : 0<a+b)
    (hWx : wx=a*bx+(a+b)*cx) (hWy : wy=a*bY+(a+b)*cy)
    (hW : n2 wx wy≤L^2) :
    sd px py wx wy<L^2 := by
  let R := n2 px py
  let ρ := 2*a+b
  have hR0 : 0≤R := n2_nonneg _ _
  have hRR : R≤L^2 := hPR
  have hρ0 : 0≤ρ := by dsimp only [ρ]; linarith only [ha,hb]
  rw [sd_expand,hB] at hPB
  rw [sd_expand,hC] at hPC
  change R+1-2*dot px py bx bY=1 at hPB
  change R+1-2*dot px py cx cy≤L^2 at hPC
  have hDB : 2*dot px py bx bY=R := by linarith only [hPB]
  have hDsum : R+(1-L^2)/2≤dot px py bx bY+dot px py cx cy := by
    linarith only [hPB,hPC]
  have hFac : 0<L*(1+L)/2-R := by
    nlinarith only [hRR,mul_pos hL (sub_pos.mpr hL1)]
  have hId : L*(R+(1-L^2)/2)-R=(1-L)*(L*(1+L)/2-R) := by ring
  have hV : R<L*(dot px py bx bY+dot px py cx cy) := by
    have hm := mul_le_mul_of_nonneg_left hDsum hL.le
    nlinarith only [hId,hm,mul_pos (sub_pos.mpr hL1) hFac]
  have hDC : R<2*L*dot px py cx cy := by
    have hm := congrArg (fun z : ℝ => L*z) hDB
    nlinarith only [hm,hV,mul_nonneg (sub_nonneg.mpr hL1.le) hR0]
  have hWeq : 2*L*dot px py wx wy =
      2*a*(L*(dot px py bx bY+dot px py cx cy)) + b*(2*L*dot px py cx cy) := by
    unfold dot
    rw [hWx,hWy]
    ring
  have hWeighted : R*ρ<2*L*dot px py wx wy := by
    have hb' := mul_nonneg hb (sub_nonneg.mpr hDC.le)
    have ha' := mul_nonneg (show 0≤2*a by linarith only [ha]) (sub_nonneg.mpr hV.le)
    dsimp only [ρ]
    by_cases hA : 0<a
    · have hp := mul_pos (show 0<2*a by linarith only [hA]) (sub_pos.mpr hV)
      nlinarith only [hWeq,hp,hb']
    · have hBpos : 0<b := by linarith only [le_of_not_gt hA,hab]
      have hp := mul_pos hBpos (sub_pos.mpr hDC)
      nlinarith only [hWeq,hp,ha']
  have hBC : dot bx bY cx cy≤1 := by
    have hh := sd_nonneg bx bY cx cy
    rw [sd_expand,hB,hC] at hh
    linarith only [hh]
  have hNexp : n2 wx wy=a^2+(a+b)^2+2*a*(a+b)*dot bx bY cx cy := by
    unfold n2 dot
    rw [hWx,hWy]
    unfold n2 at hB hC
    linear_combination a^2*hB+(a+b)^2*hC
  have hWρ : n2 wx wy≤ρ^2 := by
    have hh := mul_nonneg (mul_nonneg (show 0≤2*a by linarith only [ha]) hab.le)
      (sub_nonneg.mpr hBC)
    dsimp only [ρ]
    nlinarith only [hNexp,hh]
  have hSmall : L*sd px py wx wy < L*n2 wx wy+L*R-R*ρ := by
    have hh := congrArg (fun z : ℝ => L*z) (sd_expand px py wx wy)
    change L*sd px py wx wy=L*(R+n2 wx wy-2*dot px py wx wy) at hh
    nlinarith only [hh,hWeighted]
  have hFinal : L*sd px py wx wy < L*(L^2) := by
    by_cases hBig : L≤ρ
    · have h₁ := mul_nonneg (sub_nonneg.mpr hBig) hR0
      have h₂ := mul_nonneg (sub_nonneg.mpr hW) hL.le
      nlinarith only [h₁,h₂,hSmall]
    · have hρL : ρ≤L := le_of_not_ge hBig
      have hWρL : n2 wx wy≤L*ρ := by
        have h₁ := mul_nonneg (sub_nonneg.mpr hρL) hρ0
        nlinarith only [h₁,hWρ]
      have h₁ := mul_nonneg (sub_nonneg.mpr hWρL) hL.le
      have h₂ := mul_nonneg (sub_nonneg.mpr hρL) (sub_nonneg.mpr hRR)
      nlinarith only [h₁,h₂,hSmall]
  by_contra! hn
  exact (not_le_of_gt hFinal) (mul_le_mul_of_nonneg_left hn hL.le)

/-- Separate combination mechanism, reusable when a normalized frame
    supplies an explicit linear combination rather than determinant signs. -/
theorem no_double_of_nonnegative_combo
    {L bx bY cx cy px py qx qy wx wy α β : ℝ}
    (hL : 0<L) (hL1 : L<1) (hB : n2 bx bY=1) (hC : n2 cx cy=1)
    (hPR : n2 px py≤L^2) (hPB : sd px py bx bY=1) (hPC : sd px py cx cy≤L^2)
    (hQR : n2 qx qy≤L^2) (hQC : sd qx qy cx cy=1) (hQB : sd qx qy bx bY≤L^2)
    (hα : 0≤α) (hβ : 0≤β) (hαβ : 0<α+β)
    (hWx : wx=α*bx+β*cx) (hWy : wy=α*bY+β*cy) (hW : n2 wx wy≤L^2)
    (hWP : sd px py wx wy=L^2) (hWQ : sd qx qy wx wy=L^2) : False := by
  by_cases hle : α≤β
  · have he : α+(β-α)=β := by ring
    have hh := half_cone_contact_strict hL hL1 hB hC hPR hPB hPC
      hα (sub_nonneg.mpr hle) (show 0<α+(β-α) by linarith only [hαβ,hle])
      (by simpa only [he] using hWx) (by simpa only [he] using hWy) hW
    exact (ne_of_lt hh) hWP
  · have hle' : β≤α := le_of_not_ge hle
    have he : β+(α-β)=α := by ring
    have hh := half_cone_contact_strict hL hL1 hC hB hQR hQC hQB
      hβ (sub_nonneg.mpr hle') (show 0<β+(α-β) by linarith only [hαβ,hle'])
      (by simpa only [he,add_comm] using hWx) (by simpa only [he,add_comm] using hWy) hW
    exact (ne_of_lt hh) hWQ

/-- The geometric sign interface when B=(1,0) and C has positive height.
    wr≥0 and det(W,C)≥0 put W in the wedge. W≠A is necessary:
    both contact vertices could be exactly L from the origin. -/
theorem wedge_coefficients {cx cy wx wy : ℝ}
    (hcy : 0<cy) (hBside : 0≤wy) (hCside : 0≤wx*cy-wy*cx)
    (hne : n2 wx wy≠0) :
    ∃ α β : ℝ, 0≤α ∧ 0≤β ∧ 0<α+β ∧ wx=α*1+β*cx ∧ wy=α*0+β*cy := by
  let α := (wx*cy-wy*cx)/cy
  let β := wy/cy
  have hα : 0≤α := div_nonneg hCside hcy.le
  have hβ : 0≤β := div_nonneg hBside hcy.le
  have hx : wx=α*1+β*cx := by
    dsimp only [α,β]
    field_simp [hcy.ne'] <;> ring
  have hy : wy=α*0+β*cy := by
    dsimp only [α,β]
    field_simp [hcy.ne'] <;> ring
  have hsum : 0<α+β := by
    by_contra! hn
    have ha : α=0 := by linarith only [hn,hα,hβ]
    have hb : β=0 := by linarith only [hn,hα,hβ]
    have hx0 : wx=0 := by simpa only [ha,hb,zero_mul,add_zero] using hx
    have hy0 : wy=0 := by simpa only [ha,hb,zero_mul,add_zero] using hy
    exact hne (by rw [hx0,hy0]; norm_num [n2])
  exact ⟨α,β,hα,hβ,hsum,hx,hy⟩

theorem no_double_in_xy_wedge
    {L cx cy px py qx qy wx wy : ℝ}
    (hL : 0<L) (hL1 : L<1) (hC : n2 cx cy=1)
    (hPR : n2 px py≤L^2) (hPB : sd px py 1 0=1) (hPC : sd px py cx cy≤L^2)
    (hQR : n2 qx qy≤L^2) (hQC : sd qx qy cx cy=1) (hQB : sd qx qy 1 0≤L^2)
    (hcy : 0<cy) (hBside : 0≤wy) (hCside : 0≤wx*cy-wy*cx)
    (hne : n2 wx wy≠0) (hW : n2 wx wy≤L^2)
    (hWP : sd px py wx wy=L^2) (hWQ : sd qx qy wx wy=L^2) : False := by
  obtain ⟨α,β,hα,hβ,hs,hx,hy⟩ := wedge_coefficients hcy hBside hCside hne
  exact no_double_of_nonnegative_combo hL hL1 (by norm_num [n2]) hC
    hPR hPB hPC hQR hQC hQB hα hβ hs hx hy hW hWP hWQ

end BlueP132TypeFour

#print axioms BlueP132TypeFour.half_cone_contact_strict
#print axioms BlueP132TypeFour.no_double_in_xy_wedge

#print axioms BlueP132V1Assembly.Geometry.ring_ring_blue_step_from


/- Offline draft for P132 B's odd red cycle: coordinate frame on any genuine chord.
   Append to the checked P132 BFrame module (same namespace).
   It uses only the existing Plane, Sq, original_sq and imports. No triangle/height. -/

namespace BlueP132BFrame

def axisDot (a b w : Plane) : ℝ :=
  (b 0-a 0)*(w 0-a 0)+(b 1-a 1)*(w 1-a 1)

def axisDet (a b w : Plane) : ℝ :=
  (b 0-a 0)*(w 1-a 1)-(b 1-a 1)*(w 0-a 0)

structure AxisFrame (a b : Plane) (D σ : ℝ) where
  X : Plane → ℝ
  Y : Plane → ℝ
  x_spec : ∀ w, X w = axisDot a b w / D
  y_spec : ∀ w, Y w = σ*(axisDet a b w / D)
  metric : ∀ p q, Sq (X p) (Y p) (X q) (Y q) = dist p q ^ 2
  Xa : X a = 0
  Ya : Y a = 0
  Xb : X b = D
  Yb : Y b = 0

namespace AxisFrame

/-- Oriented coordinates in the metric normal frame of the chord (a,b);
    σ=1 keeps the determinant orientation and σ=-1 flips it. -/
noncomputable def make (a b : Plane) (D σ : ℝ)
    (hD : 0 < D) (hab : dist a b = D) (hσ : σ = 1 ∨ σ = -1) :
    AxisFrame a b D σ := by
  let dx : ℝ := b 0-a 0
  let dy : ℝ := b 1-a 1
  let u : Plane → ℝ := fun p => p 0-a 0
  let v : Plane → ℝ := fun p => p 1-a 1
  let nX : Plane → ℝ := fun p => dx*u p+dy*v p
  let nY : Plane → ℝ := fun p => dx*v p-dy*u p
  let X : Plane → ℝ := fun p => nX p/D
  let Y₀ : Plane → ℝ := fun p => nY p/D
  let Y : Plane → ℝ := fun p => σ*Y₀ p
  have h0 : D ≠ 0 := ne_of_gt hD
  have hn : dx^2+dy^2 = D^2 := by
    calc
      dx^2+dy^2 = dist b a ^ 2 := original_sq b a
      _ = D^2 := by rw [dist_comm b a, hab]
  have he : σ^2 = 1 := by
    rcases hσ with h|h <;> norm_num [h]
  have metric : ∀ p q, Sq (X p) (Y p) (X q) (Y q) = dist p q ^ 2 := by
    intro p q
    let up : ℝ := p 0-q 0
    let vp : ℝ := p 1-q 1
    have hX : X p-X q = (dx*up+dy*vp)/D := by
      dsimp [X, nX, u, v, up, vp]
      ring
    have hY : Y p-Y q = σ*((dx*vp-dy*up)/D) := by
      dsimp [Y, Y₀, nY, u, v, up, vp]
      ring
    have halg : (dx*up+dy*vp)^2+(dx*vp-dy*up)^2 = (dx^2+dy^2)*(up^2+vp^2) := by
      ring
    calc
      Sq (X p) (Y p) (X q) (Y q) =
          ((dx*up+dy*vp)/D)^2+(σ*((dx*vp-dy*up)/D))^2 := by
        unfold Sq
        rw [hX,hY]
      _ = (((dx*up+dy*vp)^2)+((dx*vp-dy*up)^2))/D^2 := by
        rw [mul_pow, he, one_mul]
        ring
      _ = (D^2*(up^2+vp^2))/D^2 := by rw [halg, hn]
      _ = up^2+vp^2 := by field_simp [h0] <;> ring
      _ = dist p q ^ 2 := original_sq p q
  have hXa : X a = 0 := by simp [X, nX, u, v]
  have hYa : Y a = 0 := by simp [Y, Y₀, nY, u, v]
  have hbX : nX b = D^2 := by
    change dx*dx+dy*dy = _
    nlinarith only [hn]
  have hXb : X b = D := by
    change nX b/D = D
    rw [hbX]
    field_simp [h0] <;> ring
  have hbY : nY b = 0 := by
    change dx*dy-dy*dx = _
    ring
  have hYb : Y b = 0 := by
    change σ*(nY b/D) = 0
    rw [hbY, zero_div, mul_zero]
  exact ⟨X,Y, (fun _ => rfl), (fun _ => rfl), metric, hXa,hYa,hXb,hYb⟩

variable {a b : Plane} {D σ : ℝ}

theorem pos_side (F : AxisFrame a b D σ) (hD : 0 < D) (w : Plane) :
    0 < F.Y w ↔ 0 < σ*axisDet a b w := by
  rw [F.y_spec w, ← mul_div_assoc]
  simpa only [zero_mul] using
    (lt_div_iff₀ hD : 0 < (σ*axisDet a b w)/D ↔ 0*D < σ*axisDet a b w)

theorem neg_side (F : AxisFrame a b D σ) (hD : 0 < D) (w : Plane) :
    F.Y w < 0 ↔ σ*axisDet a b w < 0 := by
  rw [F.y_spec w, ← mul_div_assoc]
  simpa only [zero_mul] using
    (div_lt_iff₀ hD : (σ*axisDet a b w)/D < 0 ↔ σ*axisDet a b w < 0*D)

theorem side_product (F : AxisFrame a b D σ) (hD : 0 < D)
    (hσ : σ = 1 ∨ σ = -1) (u v : Plane) :
    F.Y u * F.Y v = (axisDet a b u * axisDet a b v) / D^2 := by
  have h0 : D ≠ 0 := ne_of_gt hD
  rw [F.y_spec u, F.y_spec v]
  rcases hσ with hs|hs <;> rw [hs] <;> field_simp [h0] <;> ring

/-- Same strict side does not depend on which vertical orientation was chosen. -/
theorem same_side (F : AxisFrame a b D σ) (hD : 0 < D)
    (hσ : σ = 1 ∨ σ = -1) (u v : Plane) :
    0 < F.Y u * F.Y v ↔ 0 < axisDet a b u * axisDet a b v := by
  rw [F.side_product hD hσ u v]
  have hd2 : 0 < D^2 := pow_pos hD _
  simpa only [zero_mul] using
    (lt_div_iff₀ hd2 : 0 < (axisDet a b u * axisDet a b v) / D^2 ↔
      0*D^2 < axisDet a b u * axisDet a b v)

/-- Opposite strict sides are likewise invariant under reflection. -/
theorem opp_side (F : AxisFrame a b D σ) (hD : 0 < D)
    (hσ : σ = 1 ∨ σ = -1) (u v : Plane) :
    F.Y u * F.Y v < 0 ↔ axisDet a b u * axisDet a b v < 0 := by
  rw [F.side_product hD hσ u v]
  have hd2 : 0 < D^2 := pow_pos hD _
  simpa only [zero_mul] using
    (div_lt_iff₀ hd2 : (axisDet a b u * axisDet a b v) / D^2 < 0 ↔
      axisDet a b u * axisDet a b v < 0*D^2)

/-- Choose the vertical sign to put a specified off-axis point above the chord.
    Neither the frame nor this construction uses any isosceles/height facts. -/
noncomputable def makePositive (a b w : Plane) (D : ℝ)
    (hD : 0 < D) (hab : dist a b = D) :
    AxisFrame a b D (if 0 < axisDet a b w then 1 else -1) :=
  make a b D _ hD hab (by
    by_cases h : 0 < axisDet a b w
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h))

theorem positive_chosen (a b w : Plane) (D : ℝ)
    (hD : 0 < D) (hab : dist a b = D) (hw : axisDet a b w ≠ 0) :
    0 < (makePositive a b w D hD hab).Y w := by
  apply ((makePositive a b w D hD hab).pos_side hD w).mpr
  by_cases h : 0 < axisDet a b w
  · simpa only [if_pos h, one_mul] using h
  · have hn : axisDet a b w < 0 := lt_of_le_of_ne (le_of_not_gt h) hw
    simpa only [if_neg h, neg_mul, one_mul] using (neg_pos.mpr hn)

end AxisFrame
end BlueP132BFrame

/- Adapter convention for P132UniqueD.side:
   axisDet a b w = (b₀-a₀)(w₁-a₁)-(b₁-a₁)(w₀-a₀).
   If the old side definition uses exactly this order, change the goal to the
   axisDet expression or simp [axisDet, BlueP132UniqueD.side] after confirming
   that declaration's argument order. If old orientation is the negative,
   use σ=-1 for the individual inequalities. same_side / opp_side need no
   orientation choice. This avoids assuming any ordering on red edges. -/



/- P132 odd ring, type-4 exterior double: nontrigonometric scalar core.
   Normalize omitted center A=0 and D=1.  B,C are its red neighbors,
   P,Q the corresponding onward red ring vertices.  The blue exterior
   point W lies in the nonnegative B,C cone; the coefficient comparison
   chooses the nearer of P,Q. Suggested imports Linarith, Ring,
   LinearCombination, FieldSimp. -/
namespace BlueP132TypeFour

def OppositeSigns (u v : ℝ) : Prop := (0<u ∧ v<0) ∨ (u<0 ∧ 0<v)

/-- If AB properly crosses C--Q and separates W,Q, and AC properly
    crosses B--P and separates W,P, then W is in the wedge. Coordinates
    have A=0, B=(1,0), C=(cx,cy) with cy>0. The sign at AC is the
    determinant with C first; at W this is negative, hence det(W,C)>0. -/
theorem exterior_wedge_signs
    {cx cy px py qy wx wy : ℝ} (hcy : 0<cy)
    (hABred : OppositeSigns cy qy)
    (hABblue : OppositeSigns wy qy)
    (hACred : OppositeSigns (-cy) (cx*py-cy*px))
    (hACblue : OppositeSigns (cx*wy-cy*wx) (cx*py-cy*px)) :
    0<wy ∧ 0<wx*cy-wy*cx := by
  have hQ : qy<0 := by
    rcases hABred with h|h
    · exact h.2
    · linarith only [h.1,hcy]
  have hW : 0<wy := by
    rcases hABblue with h|h
    · exact h.1
    · linarith only [h.2,hQ]
  have hPs : 0<cx*py-cy*px := by
    rcases hACred with h|h
    · linarith only [h.1,hcy]
    · exact h.2
  have hWs : cx*wy-cy*wx<0 := by
    rcases hACblue with h|h
    · linarith only [h.2,hPs]
    · exact h.1
  exact ⟨hW,by nlinarith only [hWs]⟩

end BlueP132TypeFour

#print axioms BlueP132TypeFour.half_cone_contact_strict
#print axioms BlueP132TypeFour.no_double_in_xy_wedge


/- Assemble after AxisFrame and BlueP132TypeFour. The four input side statements
   are precisely the strict opposite determinant signs at AB and AC, before choosing
   the vertical orientation. No red-cycle indexing or comparison-edge theorem here. -/
namespace BlueP132TypeFour

open BlueP132BFrame

private theorem opposite_scale_div_sq {D σ u v : ℝ} (hD : 0<D)
    (hσ : σ=1 ∨ σ = -1) (h : OppositeSigns u v) :
    OppositeSigns (σ*u/D^2) (σ*v/D^2) := by
  have hD2 : 0<D^2 := pow_pos hD _
  rcases hσ with hs | hs
  · rw [hs, one_mul, one_mul]
    rcases h with h | h
    · exact Or.inl ⟨div_pos h.1 hD2,div_neg_of_neg_of_pos h.2 hD2⟩
    · exact Or.inr ⟨div_neg_of_neg_of_pos h.1 hD2,div_pos h.2 hD2⟩
  · rw [hs, neg_one_mul, neg_one_mul]
    rcases h with h | h
    · exact Or.inr ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr h.1) hD2,
        div_pos (neg_pos.mpr h.2) hD2⟩
    · exact Or.inl ⟨div_pos (neg_pos.mpr h.1) hD2,
        div_neg_of_neg_of_pos (neg_lt_zero.mpr h.2) hD2⟩

private theorem frame_normalized_det {A B : Plane} {D σ : ℝ}
    (F : AxisFrame A B D σ) (hD : 0<D) (hAB : dist A B=D) (C W : Plane) :
    (F.X C/D)*(F.Y W/D)-(F.Y C/D)*(F.X W/D) = σ*axisDet A C W/D^2 := by
  have hside : (B 0-A 0)^2+(B 1-A 1)^2 = D^2 := by
    calc
      _ = dist B A ^ 2 := original_sq B A
      _ = _ := by rw [dist_comm B A,hAB]
  have halg : axisDot A B C * axisDet A B W - axisDet A B C * axisDot A B W =
      ((B 0-A 0)^2+(B 1-A 1)^2)*axisDet A C W := by
    unfold axisDot axisDet
    ring
  rw [F.x_spec C,F.y_spec C,F.x_spec W,F.y_spec W]
  calc
    _ = σ*(axisDot A B C*axisDet A B W-axisDet A B C*axisDot A B W)/D^4 := by
      field_simp [hD.ne'] <;> ring
    _ = σ*(D^2*axisDet A C W)/D^4 := by rw [halg,hside]
    _ = _ := by field_simp [hD.ne'] <;> ring

private theorem frame_normalized_sq {A B : Plane} {D σ : ℝ}
    (F : AxisFrame A B D σ) (U V : Plane) :
    sd (F.X U/D) (F.Y U/D) (F.X V/D) (F.Y V/D) =
      (dist U V/D)^2 := by
  calc
    _ = Sq (F.X U) (F.Y U) (F.X V) (F.Y V)/D^2 := by
      unfold sd Sq
      rw [← sub_div,← sub_div,div_pow,div_pow,← add_div]
    _ = _ := by rw [F.metric U V,div_pow]

private theorem frame_normalized_n2 {A B : Plane} {D σ : ℝ}
    (F : AxisFrame A B D σ) (U : Plane) :
    n2 (F.X U/D) (F.Y U/D) = (dist U A/D)^2 := by
  simpa [n2,sd,F.Xa,F.Ya] using frame_normalized_sq F U A

private theorem frame_square_le {D s r : ℝ} (hD : 0<D) (hr : 0≤r) (hrs : r≤s) :
    (r/D)^2 ≤ (s/D)^2 := by
  have hu : 0≤r/D := div_nonneg hr hD.le
  have hle : r/D≤s/D := div_le_div_of_nonneg_right hrs hD.le
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show 0≤s/D+r/D from add_nonneg (hu.trans hle) hu)
  nlinarith only [hp]

/-- A type-4 exterior double is impossible. A is the omitted cycle vertex;
    B,C are its adjacent cycle vertices; P,Q are the two next cycle vertices.
    Supply all four crossing-side disjunctions using the same signed determinant. -/
theorem exterior_type4_impossible
    {A B C P Q W : Plane} {D s : ℝ}
    (hD : 0<D) (hs : 0<s) (hsD : s<D)
    (hAB : dist A B=D) (hCA : dist C A=D)
    (hPA : dist P A≤s) (hPB : dist P B=D) (hPC : dist P C≤s)
    (hQA : dist Q A≤s) (hQC : dist Q C=D) (hQB : dist Q B≤s)
    (hWA : dist W A≤s) (hPW : dist P W=s) (hQW : dist Q W=s)
    (hABred : OppositeSigns (axisDet A B C) (axisDet A B Q))
    (hABblue : OppositeSigns (axisDet A B W) (axisDet A B Q))
    (hACred : OppositeSigns (axisDet A C B) (axisDet A C P))
    (hACblue : OppositeSigns (axisDet A C W) (axisDet A C P)) : False := by
  let σ : ℝ := if 0<axisDet A B C then 1 else -1
  let F : AxisFrame A B D σ := AxisFrame.makePositive A B C D hD hAB
  let X : Plane → ℝ := fun p => F.X p/D
  let Y : Plane → ℝ := fun p => F.Y p/D
  have hσ : σ=1 ∨ σ = -1 := by
    dsimp only [σ]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hCoff : axisDet A B C≠0 := by
    rcases hABred with h | h
    · exact ne_of_gt h.1
    · exact ne_of_lt h.1
  have hCy : 0<Y C := div_pos (AxisFrame.positive_chosen A B C D hD hAB hCoff) hD
  have hXB : X B=1 := by simp [X,F.Xb,hD.ne']
  have hYB : Y B=0 := by simp [Y,F.Yb]
  have hdet (V U : Plane) : X V*Y U-Y V*X U=σ*axisDet A V U/D^2 :=
    frame_normalized_det F hD hAB V U
  have opposite (V U T : Plane)
      (h : OppositeSigns (axisDet A V U) (axisDet A V T)) :
      OppositeSigns (X V*Y U-Y V*X U) (X V*Y T-Y V*X T) := by
    rw [hdet V U,hdet V T]
    exact opposite_scale_div_sq hD hσ h
  have hABr : OppositeSigns (Y C) (Y Q) := by
    simpa only [hXB,hYB,one_mul,zero_mul,sub_zero] using opposite B C Q hABred
  have hABb : OppositeSigns (Y W) (Y Q) := by
    simpa only [hXB,hYB,one_mul,zero_mul,sub_zero] using opposite B W Q hABblue
  have hACr : OppositeSigns (-Y C) (X C*Y P-Y C*X P) := by
    simpa only [hXB,hYB,mul_zero,mul_one,zero_sub] using opposite C B P hACred
  have hACb : OppositeSigns (X C*Y W-Y C*X W) (X C*Y P-Y C*X P) :=
    opposite C W P hACblue
  obtain ⟨hWy,hWdet⟩ := exterior_wedge_signs hCy hABr hABb hACr hACb
  have hWne : n2 (X W) (Y W)≠0 := by
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (X W)) (pow_pos hWy _))
  have hnorm (U : Plane) : n2 (X U) (Y U)=(dist U A/D)^2 :=
    frame_normalized_n2 F U
  have hsq (U V : Plane) : sd (X U) (Y U) (X V) (Y V)=(dist U V/D)^2 :=
    frame_normalized_sq F U V
  have hNC : n2 (X C) (Y C)=1 := by rw [hnorm,hCA]; simp [hD.ne']
  have hNP : n2 (X P) (Y P)≤(s/D)^2 := by
    rw [hnorm]
    exact frame_square_le hD dist_nonneg hPA
  have hNQ : n2 (X Q) (Y Q)≤(s/D)^2 := by
    rw [hnorm]
    exact frame_square_le hD dist_nonneg hQA
  have hNW : n2 (X W) (Y W)≤(s/D)^2 := by
    rw [hnorm]
    exact frame_square_le hD dist_nonneg hWA
  have hredPB : sd (X P) (Y P) 1 0=1 := by
    have hh := hsq P B
    rw [hXB,hYB,hPB] at hh
    simpa [hD.ne'] using hh
  have hredQC : sd (X Q) (Y Q) (X C) (Y C)=1 := by
    rw [hsq,hQC]
    simp [hD.ne']
  have hshortPC : sd (X P) (Y P) (X C) (Y C)≤(s/D)^2 := by
    rw [hsq]
    exact frame_square_le hD dist_nonneg hPC
  have hshortQB : sd (X Q) (Y Q) 1 0≤(s/D)^2 := by
    have hh := hsq Q B
    rw [hXB,hYB] at hh
    exact hh.trans_le (frame_square_le hD dist_nonneg hQB)
  have hbluePW : sd (X P) (Y P) (X W) (Y W)=(s/D)^2 := by rw [hsq,hPW]
  have hblueQW : sd (X Q) (Y Q) (X W) (Y W)=(s/D)^2 := by rw [hsq,hQW]
  exact no_double_in_xy_wedge (div_pos hs hD)
    ((div_lt_iff₀ hD).mpr (by simpa only [one_mul] using hsD))
    hNC hNP hredPB hshortPC hNQ hredQC hshortQB hCy hWy.le hWdet.le
    hWne hNW hbluePW hblueQW

end BlueP132TypeFour

#print axioms BlueP132TypeFour.exterior_type4_impossible


/- Append after import P132BKernel, in the assembly namespace. This is a
   candidate Lean interface, not a fresh compiled result. The type-4/pair
   classification is deliberately a hypothesis, not silently asserted. -/
namespace BlueP132V1Assembly

open scoped Classical

theorem Geometry.odd_ring_blue_pair_covers
    {A H : Finset Plane} {D s t : ℝ} {z a b p x y c : Plane}
    (G : Geometry A D s t z a b) (hHA : H ⊆ A) (hp : p ∈ A)
    (hNR : ∀ u ∈ H, dist p u ≠ D)
    (hc : c ∈ H) (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
    (hpx : dist p x = s) (hpy : dist p y = s)
    (hcx : dist c x = D) (hcy : dist c y = D)
    (hcOnly : ∀ w ∈ H, dist c w = D → w = x ∨ w = y) :
    (H.filter (fun w => dist p w = s)) = {x, y} := by
  classical
  have hpc : dist p c ≤ s := by
    by_cases h : p = c
    · rw [h, dist_self]
      exact (positive_radius G.blue_mem).le
    · exact G.non_diameter_dist_le_blue hp (hHA hc) h (hNR c hc)
  have hwxy (w : Plane) (hw : w ∈ H) (hpw : dist p w = s) :
      w = x ∨ w = y := by
    have hd : dist c w = D :=
      G.common_red_parent_forces_third_diameter
        (hHA hc) (hHA hx) (hHA hy) (hHA hw) hxy hpc hpx hpy hpw hcx hcy
    by_cases hwc : w = c
    · subst w
      rw [dist_self] at hd
      exact ((ne_of_gt (positive_radius G.diam_mem)) hd.symm).elim
    · exact hcOnly w hw hd
  ext w
  constructor
  · intro hw
    obtain ⟨hwH, hpw⟩ := Finset.mem_filter.mp hw
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hwxy w hwH hpw
  · intro hw
    rcases (show w = x ∨ w = y by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw) with h | h
    · subst w
      exact Finset.mem_filter.mpr ⟨hx, hpx⟩
    · subst w
      exact Finset.mem_filter.mpr ⟨hy, hpy⟩

theorem Geometry.odd_ring_blue_card_le_two
    {A H : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (hHA : H ⊆ A) (hp : p ∈ A)
    (hNR : ∀ u ∈ H, dist p u ≠ D)
    (hPair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      dist p x = s → dist p y = s →
      ∃ c ∈ H, dist c x = D ∧ dist c y = D ∧
        ∀ w ∈ H, dist c w = D → w = x ∨ w = y) :
    (H.filter (fun w => dist p w = s)).card ≤ 2 := by
  classical
  let C := H.filter (fun w => dist p w = s)
  change C.card ≤ 2
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    by_cases hY : ∃ y ∈ C, x ≠ y
    · obtain ⟨y, hy, hxy⟩ := hY
      obtain ⟨hxH, hpx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyH, hpy⟩ := Finset.mem_filter.mp hy
      obtain ⟨c, hc, hcx, hcy, hcOnly⟩ := hPair x hxH y hyH hxy hpx hpy
      have heq : C = {x, y} :=
        G.odd_ring_blue_pair_covers hHA hp hNR hc hxH hyH hxy hpx hpy hcx hcy hcOnly
      rw [heq]
      simp [hxy]
    · have hsub : C ⊆ {x} := by
        intro w hw
        have hwx : w = x := by
          by_contra h
          exact hY ⟨w, hw, Ne.symm h⟩
        simpa only [Finset.mem_singleton] using hwx
      exact (Finset.card_le_card hsub).trans (by simp)
  · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    simp [hempty]

end BlueP132V1Assembly


namespace BlueP132V1Assembly
open scoped Classical BigOperators

theorem Geometry.odd_ring_exterior_count_of_centers
    {A T H : Finset Plane} {D s t : ℝ} {z a b : Plane} {V : Type*} [DecidableEq V]
    (G : Geometry A D s t z a b)
    (hT : T ⊆ A) (hH : H ⊆ A) (hz : z ∈ H)
    (active : Finset V) (L R : V → Plane)
    (hdegree : ∀ q ∈ H, (neighborsAt T s q).card ≤ 2)
    (hcenters : ∀ q ∈ H, (neighborsAt T s q).card = 2 →
      ∃ j ∈ active, L j ≠ R j ∧
        L j ∈ neighborsAt T s q ∧ R j ∈ neighborsAt T s q) :
    (∑ q ∈ H, (neighborsAt T s q).card) ≤ H.card - 1 + active.card := by
  classical
  let N := neighborsAt T s
  let Doubles := H.filter (fun q => (N q).card = 2)
  let assign (q : Plane) := if h : q ∈ Doubles then
    some (Classical.choose (hcenters q (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2))
    else none
  let active' := active.image (fun j => some j)
  have hA : active'.card = active.card :=
    Finset.card_image_of_injective _ (Option.some_injective V)
  have hD : Doubles.card ≤ active'.card := by
    apply Finset.card_le_card_of_injOn assign
    · intro q hq
      change q ∈ Doubles at hq
      obtain ⟨hHq,hq₂⟩ := Finset.mem_filter.mp hq
      have hh := Classical.choose_spec (hcenters q hHq hq₂)
      change assign q ∈ active'
      simpa only [assign,dite_eq_left hq,active'] using
        (Finset.mem_image.mpr ⟨_,hh.1,rfl⟩ : some (Classical.choose (hcenters q hHq hq₂)) ∈ active')
    · intro p hp q hq he
      change p ∈ Doubles at hp
      change q ∈ Doubles at hq
      obtain ⟨hHp,hp₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨hHq,hq₂⟩ := Finset.mem_filter.mp hq
      have hu := Classical.choose_spec (hcenters p hHp hp₂)
      have hv := Classical.choose_spec (hcenters q hHq hq₂)
      have he'χ : Classical.choose (hcenters p hHp hp₂) = Classical.choose (hcenters q hHq hq₂) := by
        exact Option.some.inj (by simpa only [assign,dite_eq_left hp,dite_eq_left hq] using he)
      rw [← he'χ] at hv
      exact neighbor_pairs_unique G hT hH hHp hHq hu.2.2.1 hu.2.2.2 hu.2.1 hv.2.2.1 hv.2.2.2
  have hex : (∑ q ∈ H, ((N q).card - 1)) ≤ active.card := by
    have hsum : (∑ q ∈ H, ((N q).card - 1)) = Doubles.card := by
      have hEq : (∑ q ∈ H, ((N q).card - 1)) =
          ∑ q ∈ H, (if (N q).card=2 then (1:ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hb := hdegree q hq
        change (N q).card ≤ 2 at hb
        by_cases h : (N q).card=2 <;> simp only [h,if_true,if_false] <;> omega
      rw [hEq,← Finset.sum_filter]
      simp only [Doubles,Finset.sum_const,Nat.nsmul_eq_mul,mul_one]
    rw [hsum]
    exact hD.trans_eq hA
  have hanchor : N z = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    have hh := G.no_escape w (hT hw)
    rw [dist_comm w z,he] at hh
    exact (not_le_of_gt G.third_lt) hh
  exact BlueP132Ledger.edge_sum_le_slots H N z hz hanchor active.card hex

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.odd_ring_exterior_count_of_centers


namespace BlueP132V1Assembly
open scoped Classical

noncomputable def redShell (A : Finset Plane) (D : ℝ) (center : Plane) : Finset Plane :=
  A.filter (fun p => dist p center=D)

private theorem argmax_red_shell_chord
    {A : Finset Plane} {D : ℝ} {c x y : Plane}
    (hx : x ∈ redShell A D c) (hy : y ∈ redShell A D c) (hxy : x ≠ y) :
    ∃ p ∈ redShell A D c, ∃ q ∈ redShell A D c, p ≠ q ∧
      ∀ u ∈ redShell A D c, ∀ v ∈ redShell A D c, dist u v ≤ dist p q := by
  classical
  let E := redShell A D c
  let W := E.product E
  have hE : W.Nonempty := ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨⟨p,q⟩,hmem,hmax⟩ := Finset.exists_max_image W (fun p : Pairs => dist p.1 p.2) hE
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
  have hmax' (u : Plane) (hu : u ∈ E) (v : Plane) (hv : v ∈ E) :
      dist u v ≤ dist p q :=
    hmax (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
  have hne : p ≠ q := by
    intro h
    have hh := hmax' x hx y hy
    rw [h,dist_self] at hh
    exact (not_le_of_gt (dist_pos.mpr hxy)) hh
  exact ⟨p,hp,q,hq,hne,hmax'⟩

/-- A diameter neighbor with a further diameter edge has to be one of
    the two extreme leaves, when the red-shell extremes maximize its chord. -/
theorem Geometry.red_shell_onward_contact_is_extreme
    {A : Finset Plane} {D s t : ℝ} {z a b c x y u q : Plane}
    (G : Geometry A D s t z a b)
    (hx : x ∈ redShell A D c) (hy : y ∈ redShell A D c)
    (hu : u ∈ redShell A D c) (hxy : x ≠ y)
    (hMax : ∀ v ∈ redShell A D c, ∀ w ∈ redShell A D c, dist v w ≤ dist x y)
    (hq : q ∈ A) (hqc : q ≠ c) (hqu : dist q u = D) :
    u=x ∨ u=y := by
  obtain ⟨hxA,hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA,hyc⟩ := Finset.mem_filter.mp hy
  obtain ⟨huA,huc⟩ := Finset.mem_filter.mp hu
  have hD := positive_radius G.diam_mem
  have hbase := G.pair_dist_le_diameter hxA hyA
  have hsq := BlueP132BFrame.sq_le_of_dist_le hbase
  have hwide : (dist x y)^2 ≤ 2*D^2 := by nlinarith only [hsq,sq_nonneg D]
  exact BlueP132WideChord.shorter_shell_contact_is_one_of_extreme_neighbours c x y u q
    D (dist x y) D hD (dist_pos.mpr hxy) hwide hD.le le_rfl hxc hyc huc rfl
    (hMax u hu x hx) (hMax u hu y hy) hqc hqu
    (G.pair_dist_le_diameter hq hxA) (G.pair_dist_le_diameter hq hyA)

/-- Given the two incident ring edges and their two onward red edges,
    a blue edge from an exterior point with no red contacts cannot end
    at a pendant of that center. No cyclic indexing is used here. -/
theorem Geometry.blue_cannot_reach_nonring_pendant
    {A : Finset Plane} {D s t : ℝ} {z a b c u v w q u₁ v₁ : Plane}
    (G : Geometry A D s t z a b)
    (hu : u ∈ redShell A D c) (hv : v ∈ redShell A D c)
    (hw : w ∈ redShell A D c) (huv : u ≠ v)
    (hu₁ : u₁ ∈ A) (hv₁ : v₁ ∈ A) (hu₁c : u₁ ≠ c) (hv₁c : v₁ ≠ c)
    (hu₁red : dist u₁ u=D) (hv₁red : dist v₁ v=D)
    (hwu : w ≠ u) (hwv : w ≠ v) (hqc : q ≠ c)
    (hqu : dist q u≤s) (hqv : dist q v≤s) :
    dist q w ≠ s := by
  intro hqw
  obtain ⟨x,hx,y,hy,hxy,hMax⟩ := argmax_red_shell_chord hu hv huv
  have heu := G.red_shell_onward_contact_is_extreme hx hy hu hxy hMax hu₁ hu₁c hu₁red
  have hev := G.red_shell_onward_contact_is_extreme hx hy hv hxy hMax hv₁ hv₁c hv₁red
  have hMax' : ∀ i ∈ redShell A D c, ∀ j ∈ redShell A D c, dist i j ≤ dist u v := by
    intro i hi j hj
    rcases heu with h1 | h1 <;> rcases hev with h2 | h2
    · exact (huv (h1.trans h2.symm)).elim
    · simpa only [h1,h2] using hMax i hi j hj
    · simpa only [h1,h2,dist_comm y x] using hMax i hi j hj
    · exact (huv (h1.trans h2.symm)).elim
  obtain ⟨huA,huc⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA,hvc⟩ := Finset.mem_filter.mp hv
  obtain ⟨_,hwc⟩ := Finset.mem_filter.mp hw
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have hsq := BlueP132BFrame.sq_le_of_dist_le (G.pair_dist_le_diameter huA hvA)
  have hwide : (dist u v)^2 ≤ 2*D^2 := by nlinarith only [hsq,sq_nonneg D]
  exact (BlueP132WideChord.shorter_shell_contact_is_one_of_extreme_neighbours c u v w q
    D (dist u v) s hD (dist_pos.mpr huv) hwide hs.le G.blue_lt.le huc hvc hwc rfl
    (hMax' w hw u hu) (hMax' w hw v hv) hqc hqw hqu hqv).elim hwu hwv

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.blue_cannot_reach_nonring_pendant


namespace BlueP132RingCharges

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem blocked_card_eq_active_add_falls (next : Equiv.Perm V) (active : Finset V) :
    (blocked next active).card = active.card + (stepThreeFalls next active).card := by
  classical
  let L := Finset.univ.filter (fun i => next.symm i ∈ active)
  let R := Finset.univ.filter (fun i => next (next i) ∈ active)
  have heq : blocked next active = R ∪ (L \ R) := by
    ext i
    simp only [blocked,L,R,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
      Finset.mem_sdiff]
    tauto
  have hR : active.image (fun i => next.symm (next.symm i)) = R := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      simpa [R] using hi
    · intro hj
      have hh := (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨next (next j),hh,by simp⟩
  have hRcard : R.card = active.card := by
    rw [←hR]
    exact Finset.card_image_of_injective _ (fun _ _ h => next.symm.injective (next.symm.injective h))
  have hF : (stepThreeFalls next active).image next = L \ R := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hh := (Finset.mem_filter.mp hj).2
      simp [L,R,hh.1,hh.2]
    · intro hi
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_image.mpr ⟨next.symm i,?_,by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,?_⟩
      simpa [R] using hb
  have hFcard : (L \ R).card = (stepThreeFalls next active).card := by
    rw [←hF,Finset.card_image_of_injective _ next.injective]
  have hDis : Disjoint R (L \ R) := Finset.disjoint_sdiff
  rw [heq,Finset.card_union_of_disjoint hDis,hRcard,hFcard]

def available (next : Equiv.Perm V) (active pendant : Finset V) : Finset V :=
  (Finset.univ \ blocked next active) ∪ pendant

theorem available_plus_active_le (next : Equiv.Perm V) (active occupied pendant : Finset V)
    (hPendant : ∀ i ∈ pendant, i ∈ occupied ∨ next i ∈ occupied)
    (hRight : ∀ i ∈ pendant, i ∈ occupied → next i ∉ occupied →
      next (next i) ∉ active) :
    (available next active pendant).card+active.card ≤ Fintype.card V+occupied.card := by
  classical
  let B := blocked next active
  let S := (Finset.univ : Finset V) \ B
  have he : available next active pendant = S ∪ (pendant ∩ B) := by
    ext i
    simp only [available,S,B,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,
      Finset.mem_inter]
    tauto
  have hd : Disjoint S (pendant ∩ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have hs : S.card = Fintype.card V - B.card := by
    simp only [S, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
  have hb : B.card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ B)
  have hB := blocked_card_eq_active_add_falls next active
  have hoo := pendant_blocked_card next occupied active pendant hPendant hRight
  change B.card = _ at hB
  change (pendant ∩ B).card ≤ _ at hoo
  rw [he,Finset.card_union_of_disjoint hd,hs]
  omega

end BlueP132RingCharges

#print axioms BlueP132RingCharges.blocked_card_eq_active_add_falls
#print axioms BlueP132RingCharges.available_plus_active_le


/- P132 odd-ring pendant/ring blue step ±2. Actual line signs.
   Append/import after checked P132BKernel + ring-ring geometry + rotation.
   Offline draft, no Windows or ProofMesh actions. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side Opposite diam_pair_strict_sides long_pair_crosses_anchor_diameter)

private theorem first_positive_iff_not_second_of_opposite
    {a b p q : Plane} (H : Opposite a b p q) :
    (0<side a b p) ↔ ¬(0<side a b q) := by
  rcases H with ⟨hP,hQ⟩ | ⟨hP,hQ⟩
  · exact ⟨fun _ => not_lt_of_ge hQ.le,fun _ => hP⟩
  · exact ⟨fun h => ((not_lt_of_ge hP.le) h).elim,fun h => (h hQ).elim⟩

/-- Same-side version of checked uncut_red_path_odd_of_opposite:
    every step is the same disjoint red comparison, so equal endpoint
    sign truth values force even length. -/
theorem uncut_red_path_even_of_same
    (A : Finset Plane) (D : ℝ) (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    (a b : Plane) (ha : a∈A) (hb : b∈A) (habne : a≠b) (hab : dist a b=D)
    (w : ℕ → Plane) (len : ℕ) (hw : ∀ i≤len,w i∈A)
    (hne : ∀ i≤len,w i≠a ∧ w i≠b)
    (hred : ∀ i<len,dist (w i) (w (i+1))=D)
    (hSame : (0<side a b (w 0)) ↔ (0<side a b (w len))) :
    len%2=0 := by
  let P (i : ℕ) : Prop := 0<side a b (w i)
  have flip (i : ℕ) (hi : i<len) : P (i+1) ↔ ¬P i := by
    have hm := diam_pair_strict_sides a b (w i) (w (i+1)) D habne
      (hne i (by omega)).1 (hne i (by omega)).2
      (hne (i+1) (by omega)).1 (hne (i+1) (by omega)).2
      hab (hred i hi)
      (hdiam _ (hw i (by omega)) _ ha) (hdiam _ (hw i (by omega)) _ hb)
      (hdiam _ (hw (i+1) (by omega)) _ ha) (hdiam _ (hw (i+1) (by omega)) _ hb)
    have hRev : Opposite a b (w (i+1)) (w i) :=
      hm.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    exact first_positive_iff_not_second_of_opposite hRev
  have alt : ∀ i≤len, P i ↔ (if i%2=0 then P 0 else ¬P 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hf := flip i (by omega)
      have hp := ih (by omega)
      by_cases he : i%2=0
      · have ho : i.succ%2≠0 := by omega
        simp only [if_pos he] at hp
        rw [if_neg ho]
        exact hf.trans (not_congr hp)
      · have ho : i.succ%2=0 := by omega
        simp only [if_neg he] at hp
        rw [if_pos ho]
        exact hf.trans ((not_congr hp).trans not_not)
  by_contra hh
  have alt' := alt len le_rfl
  rw [if_neg hh] at alt'
  have same : P 0 ↔ P len := hSame
  have absurd : P 0 ↔ ¬P 0 := same.trans alt'
  by_cases hp : P 0
  · exact (absurd.mp hp) hp
  · exact hp (absurd.mpr hp)

/-- An outside pendant has no red attachment beyond its unique parent.
    This is the distance form used by all three short-step adapters. -/
theorem Geometry.pendant_short_to_nonparent_ring
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn : 0<n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hp : p∈A) (hout : ∀ k,p≠v k)
    {d i : ℕ} (hdn : d<n) (hin : i<n) (hne : i≠d)
    (hParent : dist p (ringPoint hn v d)=D) :
    dist p (ringPoint hn v i)≤s := by
  let I : Fin n := ⟨i,hin⟩
  let J : Fin n := ⟨d,hdn⟩
  have hptI : ringPoint hn v i=v I := by
    simp only [ringPoint,I,Nat.mod_eq_of_lt hin]
  have hptJ : ringPoint hn v d=v J := by
    simp only [ringPoint,J,Nat.mod_eq_of_lt hdn]
  rw [hptI]
  have hdI : dist p (v I)∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr ⟨(p,v I),Finset.mem_offDiag.mpr ⟨hp,hmem _,hout _⟩,rfl⟩
  apply G.blue_max _ hdI
  apply lt_of_le_of_ne (G.pair_dist_le_diameter hp (hmem _))
  intro h
  have hJ : dist p (v J)=D := by rw [←hptJ]; exact hParent
  have he := exterior_has_at_most_one_red_ring_neighbor A D
    (fun _ hp' _ hq' => G.pair_dist_le_diameter hp' hq') hOdd v hinj hmem hred p hp hout I J h hJ
  exact hne (congrArg Fin.val he)

/-- Ring--pendant blue step, numbered from the blue ring endpoint zero.
    d is the red parent index of p, not the pendant itself. -/
theorem Geometry.ring_pendant_blue_short_step
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hp : p∈A) (hout : ∀ k,p≠v k) (d : ℕ) (hdn : d<n)
    (hParent : dist p (ringPoint (by omega : 0<n) v d)=D)
    (hBlue : dist (ringPoint (by omega : 0<n) v 0) p=s) :
    d=2 ∨ n-d=2 := by
  have hn : 0<n := by omega
  have ht : 0≤t := by rw [←G.za]; exact dist_nonneg
  have hs : 0<s := ht.trans_lt G.third_lt
  let pt := ringPoint hn v
  change dist p (pt d)=D at hParent
  change dist (pt 0) p=s at hBlue
  have hd0 : 0<d := by
    by_contra! h
    have hd : d=0 := by omega
    rw [hd,dist_comm p (pt 0),hBlue] at hParent
    exact (ne_of_lt G.blue_lt) hParent
  have htWrap : pt n=pt 0 := ringPoint_wrap hn v
  have member (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have short {i j : ℕ} (hi : i<n) (hj : j<n) (h1 : i+1<j) (h2 : j+1<n+i) :
      dist (pt i) (pt j)≤s :=
    G.ring_points_short_interior hn hOdd hinj hmem hred hi hj h1 h2
  have hMod : (d+(n-d))%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    omega
  have comp (e : ℕ) (he : e+1<n) (hed : e≠d) (hed' : e+1≠d)
      (h0a : dist (pt 0) (pt e)≤s) (h0b : dist (pt 0) (pt (e+1))≤s) :
      (0<side (pt e) (pt (e+1)) (pt 0)) ↔ (0<side (pt e) (pt (e+1)) (pt d)) := by
    have hpa := G.pendant_short_to_nonparent_ring hn hOdd hinj hmem hred hp hout
      hdn (by omega : e<n) hed hParent
    have hpb := G.pendant_short_to_nonparent_ring hn hOdd hinj hmem hred hp hout
      hdn he hed' hParent
    have hBlueOpp := long_pair_crosses_anchor_diameter (pt e) (pt (e+1)) (pt 0) p s D
      hs G.blue_lt (step e (by omega)) h0a h0b hpa hpb hBlue.ge
    have hRedOpp := diam_pair_strict_sides (pt e) (pt (e+1)) (pt d) p D
      (distinct (by omega) (by omega) (by omega))
      (distinct hdn (by omega) hed.symm) (distinct hdn he hed'.symm)
      (hout _) (hout _) (step e (by omega)) ((dist_comm (pt d) p).trans hParent)
      (G.pair_dist_le_diameter (member d) (member e))
      (G.pair_dist_le_diameter (member d) (member (e+1)))
      (G.pair_dist_le_diameter hp (member e))
      (G.pair_dist_le_diameter hp (member (e+1)))
    exact (first_positive_iff_not_second_of_opposite hBlueOpp).trans
      (first_positive_iff_not_second_of_opposite hRedOpp).symm
  apply BlueP132RingSteps.ring_pendant_of_comparisons d (n-d) hd0 (by omega) hMod
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    have hC := comp i (by omega) (by omega) (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
    let w (k : ℕ) := pt (d+k)
    have hEnd : w (n-d)=pt 0 := by
      dsimp only [w]
      rw [show d+(n-d)=n by omega,htWrap]
    have hStart : w 0=pt d := by dsimp only [w]; rw [Nat.add_zero]
    have hWC : (0<side (pt i) (pt (i+1)) (w 0)) ↔
        (0<side (pt i) (pt (i+1)) (w (n-d))) := by
      rw [hStart,hEnd]
      exact hC.symm
    refine uncut_red_path_even_of_same A D
      (fun _ hp' _ hq' => G.pair_dist_le_diameter hp' hq') _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step i (by omega))
      w (n-d) (fun k _ => member (d+k)) ?_ ?_ hWC
    · intro k hk
      dsimp only [w]
      by_cases h : d+k=n
      · rw [h,htWrap]
        exact ⟨distinct hn (by omega) (by omega),distinct hn (by omega) (by omega)⟩
      · exact ⟨distinct (by omega) (by omega) (by omega),
          distinct (by omega) (by omega) (by omega)⟩
    · intro k hk
      simpa only [w,Nat.add_assoc] using step (d+k) (by omega)
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    let e := d+i
    have hdi : d+1≤e := by dsimp only [e]; omega
    have hen : e+3≤n := by dsimp only [e]; omega
    have hC := comp e (by omega) (by omega) (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
    exact uncut_red_path_even_of_same A D
      (fun _ hp' _ hq' => G.pair_dist_le_diameter hp' hq') _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step e (by omega))
      pt d (fun k _ => member k)
      (fun _ hk => ⟨distinct (by omega) (by omega) (by omega),
        distinct (by omega) (by omega) (by omega)⟩)
      (fun k hk => step k (by omega)) hC

/-- Arbitrary blue ring endpoint i and parent obtained by a forward
    rotation of d steps from i. -/
theorem Geometry.ring_pendant_blue_short_step_from
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hp : p∈A) (hout : ∀ k,p≠v k)
    (i d : Fin n) (hParent : dist p (v (ringRotate i d))=D)
    (hBlue : dist (v i) p=s) : d.val=2 ∨ n-d.val=2 := by
  have hn : 0<n := by omega
  let w (k : Fin n) := v (ringRotate i k)
  have hI : Function.Injective w := hinj.comp (ringRotate_injective i)
  have hM (k : Fin n) : w k∈A := hmem _
  have hR (k : Fin n) : dist (w k) (w (fnext k))=D := by
    dsimp only [w]
    rw [ringRotate_keeps_fnext]
    exact hred _
  have hO (k : Fin n) : p≠w k := hout _
  have h0 : ringPoint hn w 0=v i := by
    unfold ringPoint
    dsimp only [w]
    rw [ringRotate_zero i _ (Nat.zero_mod n)]
  have hd : ringPoint hn w d.val=v (ringRotate i d) := by
    unfold ringPoint
    dsimp only [w]
    have he : (⟨d.val%n,Nat.mod_lt _ hn⟩ : Fin n)=d := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt d.isLt
    rw [he]
  exact G.ring_pendant_blue_short_step hn3 hOdd hI hM hR hp hO d.val d.isLt
    (by rw [hd]; exact hParent) (by rw [h0]; exact hBlue)

end BlueP132V1Assembly


/- P132 odd red ring: blue pendant-to-pendant implies neighboring parents.
   Append to P132BOddGeometryStage (or import it here). This uses the already
   checked uncut red path and BlueP132RingSteps, and no new parity induction. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (Opposite diam_pair_strict_sides long_pair_crosses_anchor_diameter)

private theorem opposite_after_two_flips {a b p q P Q : Plane}
    (hP : Opposite a b p P) (hQ : Opposite a b q Q)
    (hPQ : Opposite a b P Q) : Opposite a b p q := by
  rcases hP with ⟨hp,hP⟩ | ⟨hp,hP⟩ <;>
    rcases hQ with ⟨hq,hQ⟩ | ⟨hq,hQ⟩ <;>
    rcases hPQ with ⟨h1,h2⟩ | ⟨h1,h2⟩
  all_goals
    first
    | exact Or.inl ⟨hp,hq⟩
    | exact Or.inr ⟨hp,hq⟩
    | exfalso; exact (not_lt_of_ge hP.le) h1
    | exfalso; exact (not_lt_of_ge h1.le) hP
    | exfalso; exact (not_lt_of_ge hQ.le) h2
    | exfalso; exact (not_lt_of_ge h2.le) hQ

private theorem pendant_chord_comparison
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b)
    {u w p q P Q : Plane} (hu : u∈A) (hw : w∈A)
    (hp : p∈A) (hq : q∈A) (hP : P∈A) (hQ : Q∈A)
    (huw : u≠w) (hred : dist u w=D)
    (hpn : p≠u ∧ p≠w) (hqn : q≠u ∧ q≠w)
    (hPn : P≠u ∧ P≠w) (hQn : Q≠u ∧ Q≠w)
    (hrP : dist p P=D) (hrQ : dist q Q=D)
    (hPu : dist P u≤s) (hPw : dist P w≤s)
    (hQu : dist Q u≤s) (hQw : dist Q w≤s) (hblue : dist P Q=s) :
    Opposite u w p q := by
  have ht : 0≤t := by rw [← G.za]; exact dist_nonneg
  have hs : 0<s := ht.trans_lt G.third_lt
  have hopP := diam_pair_strict_sides u w p P D huw hpn.1 hpn.2 hPn.1 hPn.2 hred hrP
    (G.pair_dist_le_diameter hp hu) (G.pair_dist_le_diameter hp hw)
    (G.pair_dist_le_diameter hP hu) (G.pair_dist_le_diameter hP hw)
  have hopQ := diam_pair_strict_sides u w q Q D huw hqn.1 hqn.2 hQn.1 hQn.2 hred hrQ
    (G.pair_dist_le_diameter hq hu) (G.pair_dist_le_diameter hq hw)
    (G.pair_dist_le_diameter hQ hu) (G.pair_dist_le_diameter hQ hw)
  have hopBlue := long_pair_crosses_anchor_diameter u w P Q s D hs G.blue_lt hred
    hPu hPw hQu hQw hblue.ge
  exact opposite_after_two_flips hopP hopQ hopBlue

/-- Distinct parents, canonical indices 0 and d. The shortness hypotheses say
    each exterior pendant has no red neighbor on the ring except its parent.
    The only excluded comparing edges meet a parent, so the guard is 1 at
    both ends. -/
theorem Geometry.pendants_blue_short_step
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (d : ℕ) (hd0 : 0<d) (hdn : d<n)
    {P Q : Plane} (hP : P∈A) (hQ : Q∈A)
    (hPn : ∀ i,P≠v i) (hQn : ∀ i,Q≠v i)
    (hrP : dist (ringPoint (by omega : 0<n) v 0) P=D)
    (hrQ : dist (ringPoint (by omega : 0<n) v d) Q=D)
    (hPs : ∀ k<n,k≠0 → dist P (ringPoint (by omega : 0<n) v k)≤s)
    (hQs : ∀ k<n,k≠d → dist Q (ringPoint (by omega : 0<n) v k)≤s)
    (hblue : dist P Q=s) : d=1 ∨ n-d=1 := by
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  have hwrap : pt n=pt 0 := ringPoint_wrap hn v
  have member (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have hMod : (d+(n-d))%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    omega
  have comp (e : ℕ) (he : e+1<n) (he0 : 0<e)
      (hed : e≠d) (hesd : e+1≠d) :
      Opposite (pt e) (pt (e+1)) (pt 0) (pt d) :=
    pendant_chord_comparison G (member _) (member _) (member _) (member _) hP hQ
      (distinct (by omega) he (by omega)) (step e (by omega))
      ⟨distinct hn (by omega) (by omega),distinct hn he (by omega)⟩
      ⟨distinct hdn (by omega) (Ne.symm hed),distinct hdn he (Ne.symm hesd)⟩
      ⟨hPn _,hPn _⟩ ⟨hQn _,hQn _⟩ hrP hrQ
      (hPs e (by omega) (by omega)) (hPs (e+1) he (by omega))
      (hQs e (by omega) hed) (hQs (e+1) he hesd) hblue
  apply BlueP132RingSteps.pendant_pendant_of_comparisons d (n-d) hd0 (by omega) hMod
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    have hC := comp i (by omega) (by omega) (by omega) (by omega)
    let w (k : ℕ) := pt (d+k)
    have hEnd : w (n-d)=pt 0 := by
      dsimp only [w]
      rw [show d+(n-d)=n by omega,hwrap]
    have hStart : w 0=pt d := by dsimp only [w]; rw [Nat.add_zero]
    have hWC : Opposite (pt i) (pt (i+1)) (w 0) (w (n-d)) := by
      rw [hStart,hEnd]
      exact hC.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    refine uncut_red_path_odd_of_opposite A D
      (fun _ hp _ hq => G.pair_dist_le_diameter hp hq) _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step i (by omega))
      w (n-d) (fun k _ => member (d+k)) ?_ ?_ hWC
    · intro k hk
      dsimp only [w]
      by_cases h : d+k=n
      · rw [h,hwrap]
        exact ⟨distinct hn (by omega) (by omega),distinct hn (by omega) (by omega)⟩
      · exact ⟨distinct (by omega) (by omega) (by omega),
          distinct (by omega) (by omega) (by omega)⟩
    · intro k hk
      simpa only [w,Nat.add_assoc] using step (d+k) (by omega)
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    let e := d+i
    have hdi : d+1≤e := by dsimp only [e]; omega
    have hen : e+2≤n := by dsimp only [e]; omega
    have hC := comp e (by omega) (by omega) (by omega) (by omega)
    exact uncut_red_path_odd_of_opposite A D
      (fun _ hp _ hq => G.pair_dist_le_diameter hp hq) _ _ (member _) (member _)
      (distinct (by omega) (by omega) (by omega)) (step e (by omega))
      pt d (fun k _ => member k)
      (fun _ hk => ⟨distinct (by omega) (by omega) (by omega),
        distinct (by omega) (by omega) (by omega)⟩)
      (fun k hk => step k (by omega)) hC

/-- Same parent at index 0 is impossible: the chord 1--2 avoids the parent
    even for n=3 and comparisons would put that parent strictly opposite itself. -/
theorem Geometry.pendants_same_parent_not_blue
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    {P Q : Plane} (hP : P∈A) (hQ : Q∈A)
    (hPn : ∀ i,P≠v i) (hQn : ∀ i,Q≠v i)
    (hrP : dist (ringPoint (by omega : 0<n) v 0) P=D)
    (hrQ : dist (ringPoint (by omega : 0<n) v 0) Q=D)
    (hPs : ∀ k<n,k≠0 → dist P (ringPoint (by omega : 0<n) v k)≤s)
    (hQs : ∀ k<n,k≠0 → dist Q (ringPoint (by omega : 0<n) v k)≤s) :
    dist P Q≠s := by
  intro hblue
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  have member (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have hpavoid : pt 0≠pt 1 ∧ pt 0≠pt 2 :=
    ⟨distinct hn (by omega) (by omega),distinct hn (by omega) (by omega)⟩
  have hOpp : Opposite (pt 1) (pt 2) (pt 0) (pt 0) :=
    pendant_chord_comparison G (member 1) (member 2) (member 0) (member 0) hP hQ
      (distinct (by omega) (by omega) (by omega)) (ringPoint_red_next hn hred 1 (by omega))
      hpavoid hpavoid ⟨hPn _,hPn _⟩ ⟨hQn _,hQn _⟩ hrP hrQ
      (hPs 1 (by omega) (by omega)) (hPs 2 (by omega) (by omega))
      (hQs 1 (by omega) (by omega)) (hQs 2 (by omega) (by omega)) hblue
  rcases hOpp with h|h
  · exact (not_lt_of_ge h.2.le) h.1
  · exact (not_lt_of_ge h.1.le) h.2

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.pendants_blue_short_step
#print axioms BlueP132V1Assembly.Geometry.pendants_same_parent_not_blue


/- P132 B: odd-ring BLUE EDGE UNIQUENESS WITHIN ONE ALREADY-ASSIGNED INTERFACE.
   Append to the existing BlueP132BFrame namespace after AxisFrame and the checked
   cross_fan_monotone_left_sq. No common blue anchor, triangle z, or height is used.
   Hypotheses describe one oriented pair of arbitrary red anchors. No pairwise
   distinctness of the four leaves is assumed: this also covers overlap in a
   three-ring. This file is an offline Lean draft (not compiled in this turn). -/

namespace BlueP132BFrame
namespace AxisFrame

variable {a b : Plane} {D σ s : ℝ}

/-- Side assignments are by the center of the D-circle, not by literal
    screen-left/right. A's leaves are close to b; B's are close to a. -/
def GroupA (F : AxisFrame a b D σ) (s : ℝ) (u : Plane) : Prop :=
  dist u a = D ∧ dist u b ≤ s ∧ 0 < F.Y u

def GroupB (F : AxisFrame a b D σ) (s : ℝ) (v : Plane) : Prop :=
  dist v b = D ∧ dist v a ≤ s ∧ 0 < F.Y v

private theorem sq_lt_of_dist_lt_chord {u v : Plane} (hD : 0 < D)
    (h : dist u v < D) : dist u v ^ 2 < D^2 := by
  have hsum : 0 < D + dist u v :=
    add_pos_of_pos_of_nonneg hD dist_nonneg
  have hp := mul_pos (sub_pos.mpr h) hsum
  nlinarith only [hp]

/-- A-leaf: reflected at neither axis; its x-coordinate is strictly
    beyond the midpoint because it is strictly closer to b than D. -/
theorem groupA_shape (F : AxisFrame a b D σ) (hD : 0 < D) (hsD : s < D)
    {u : Plane} (hu : F.GroupA s u) :
    D/2 < F.X u ∧ 0 < F.Y u ∧ (F.X u)^2+(F.Y u)^2 = D^2 := by
  obtain ⟨hred,hshort,hY⟩ := hu
  have ha := F.metric u a
  have hb := F.metric u b
  simp only [Sq, F.Xa, F.Ya, sub_zero, hred] at ha
  simp only [Sq, F.Xb, F.Yb, sub_zero] at hb
  have hbs := sq_lt_of_dist_lt_chord hD (lt_of_le_of_lt hshort hsD)
  refine ⟨?_,hY,ha⟩
  by_contra! h
  have hp := mul_nonneg hD.le (show 0 ≤ D-2*F.X u by linarith only [h])
  nlinarith only [ha,hb,hbs,hp]

/-- B-leaf uses the reflected x'=D-x, so the same scalar theorem applies. -/
theorem groupB_shape (F : AxisFrame a b D σ) (hD : 0 < D) (hsD : s < D)
    {v : Plane} (hv : F.GroupB s v) :
    D/2 < D-F.X v ∧ 0 < F.Y v ∧ (D-F.X v)^2+(F.Y v)^2 = D^2 := by
  obtain ⟨hred,hshort,hY⟩ := hv
  have ha := F.metric v a
  have hb := F.metric v b
  simp only [Sq, F.Xa, F.Ya, sub_zero] at ha
  simp only [Sq, F.Xb, F.Yb, sub_zero, hred] at hb
  have has := sq_lt_of_dist_lt_chord hD (lt_of_le_of_lt hshort hsD)
  have hc : (D-F.X v)^2+(F.Y v)^2 = D^2 := by
    nlinarith only [hb]
  refine ⟨?_,hY,hc⟩
  by_contra! h
  have hp := mul_nonneg hD.le (show 0 ≤ 2*F.X v-D by linarith only [h])
  nlinarith only [ha,hb,has,hp]

/-- With the B-leaf fixed, increasing the A-leaf coordinate strictly
    increases the squared cross distance. -/
theorem groupA_gap_strict (F : AxisFrame a b D σ) (hD : 0 < D) (hsD : s < D)
    {u₁ u₂ v : Plane} (hu₁ : F.GroupA s u₁) (hu₂ : F.GroupA s u₂)
    (hv : F.GroupB s v) (hord : F.X u₁ < F.X u₂) :
    dist u₁ v ^ 2 < dist u₂ v ^ 2 := by
  obtain ⟨hx₁,hy₁,hc₁⟩ := F.groupA_shape hD hsD hu₁
  obtain ⟨hx₂,hy₂,hc₂⟩ := F.groupA_shape hD hsD hu₂
  obtain ⟨hxv,hyv,hcv⟩ := F.groupB_shape hD hsD hv
  let K : ℝ := Real.sqrt 3
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : K^2 = 3 := Real.sq_sqrt (by norm_num)
  have hh := cross_fan_monotone_left_sq hD hK0 hK2
    hx₂ hx₁ hxv hy₂ hy₁ hyv hc₂ hc₁ hcv hord
  have hx : D-(D-F.X v)=F.X v := by ring
  rw [hx, F.metric u₁ v, F.metric u₂ v] at hh
  exact hh

private theorem mirror_sq (F : AxisFrame a b D σ) (u v : Plane) :
    Sq (D-F.X v) (F.Y v) (D-F.X u) (F.Y u) = dist u v ^ 2 := by
  rw [← F.metric u v]
  unfold Sq
  ring

/-- With the A-leaf fixed, increasing the reflected B-leaf coordinate
    likewise strictly increases the squared cross distance. -/
theorem groupB_gap_strict (F : AxisFrame a b D σ) (hD : 0 < D) (hsD : s < D)
    {u v₁ v₂ : Plane} (hu : F.GroupA s u) (hv₁ : F.GroupB s v₁)
    (hv₂ : F.GroupB s v₂) (hord : D-F.X v₁ < D-F.X v₂) :
    dist u v₁ ^ 2 < dist u v₂ ^ 2 := by
  obtain ⟨hxu,hyu,hcu⟩ := F.groupA_shape hD hsD hu
  obtain ⟨hx₁,hy₁,hc₁⟩ := F.groupB_shape hD hsD hv₁
  obtain ⟨hx₂,hy₂,hc₂⟩ := F.groupB_shape hD hsD hv₂
  let K : ℝ := Real.sqrt 3
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : K^2 = 3 := Real.sq_sqrt (by norm_num)
  have hh := cross_fan_monotone_left_sq hD hK0 hK2
    hx₂ hx₁ hxu hy₂ hy₁ hyu hc₂ hc₁ hcu hord
  rw [F.mirror_sq u v₁, F.mirror_sq u v₂] at hh
  exact hh

private theorem circle_y_unique {X₁ X₂ Y₁ Y₂ : ℝ}
    (hX : X₁ = X₂) (hy₁ : 0 < Y₁) (hy₂ : 0 < Y₂)
    (hc₁ : X₁^2+Y₁^2 = D^2) (hc₂ : X₂^2+Y₂^2 = D^2) : Y₁ = Y₂ := by
  rw [hX] at hc₁
  have hp : (Y₁-Y₂)*(Y₁+Y₂) = 0 := by nlinarith only [hc₁,hc₂]
  rcases mul_eq_zero.mp hp with hd|hs
  · exact sub_eq_zero.mp hd
  · linarith only [hs,hy₁,hy₂]

private theorem of_coords_eq (F : AxisFrame a b D σ) {u v : Plane}
    (hx : F.X u = F.X v) (hy : F.Y u = F.Y v) : u = v := by
  have hh : dist u v ^ 2 = 0 := by
    rw [← F.metric u v,hx,hy]
    simp [Sq]
  apply dist_eq_zero.mp
  by_contra h
  have hp : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  exact (ne_of_gt (sq_pos_of_pos hp)) hh

/-- Two blue edges of length s on the same interface must have the same
    oriented endpoints. The other two cross pairs are only assumed short;
    all combinations, including coincidences, are allowed. -/
theorem one_blue_per_interface (F : AxisFrame a b D σ)
    (hD : 0 < D) (hsD : s < D) {u₁ u₂ v₁ v₂ : Plane}
    (hu₁ : F.GroupA s u₁) (hu₂ : F.GroupA s u₂)
    (hv₁ : F.GroupB s v₁) (hv₂ : F.GroupB s v₂)
    (h11 : dist u₁ v₁ = s) (h22 : dist u₂ v₂ = s)
    (h12 : dist u₁ v₂ ≤ s) (h21 : dist u₂ v₁ ≤ s) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hs12 := sq_le_of_dist_le h12
  have hs21 := sq_le_of_dist_le h21
  have huX : F.X u₁ = F.X u₂ := by
    rcases lt_trichotomy (F.X u₁) (F.X u₂) with h|h|h
    · have bad := F.groupA_gap_strict hD hsD hu₁ hu₂ hv₁ h
      rw [h11] at bad
      exact (not_lt_of_ge hs21 bad).elim
    · exact h
    · have bad := F.groupA_gap_strict hD hsD hu₂ hu₁ hv₂ h
      rw [h22] at bad
      exact (not_lt_of_ge hs12 bad).elim
  have hvXR : D-F.X v₁ = D-F.X v₂ := by
    rcases lt_trichotomy (D-F.X v₁) (D-F.X v₂) with h|h|h
    · have bad := F.groupB_gap_strict hD hsD hu₁ hv₁ hv₂ h
      rw [h11] at bad
      exact (not_lt_of_ge hs12 bad).elim
    · exact h
    · have bad := F.groupB_gap_strict hD hsD hu₂ hv₂ hv₁ h
      rw [h22] at bad
      exact (not_lt_of_ge hs21 bad).elim
  have hvX : F.X v₁ = F.X v₂ := by linarith only [hvXR]
  obtain ⟨_,hyu₁,hcu₁⟩ := F.groupA_shape hD hsD hu₁
  obtain ⟨_,hyu₂,hcu₂⟩ := F.groupA_shape hD hsD hu₂
  obtain ⟨_,hyv₁,hcv₁⟩ := F.groupB_shape hD hsD hv₁
  obtain ⟨_,hyv₂,hcv₂⟩ := F.groupB_shape hD hsD hv₂
  exact ⟨F.of_coords_eq huX (circle_y_unique huX hyu₁ hyu₂ hcu₁ hcu₂),
    F.of_coords_eq hvX (circle_y_unique hvXR hyv₁ hyv₂ hcv₁ hcv₂)⟩

end AxisFrame
end BlueP132BFrame


/- Optional arbitrary-site wrappers after checked pendant adapter and ring
   rotation. The hypothesis "red only at the parent" is stated as shortness
   below, so no assumptions about the attachment representation are needed. -/
namespace BlueP132V1Assembly
open scoped Classical

private theorem ringRotate_offset_to {n : ℕ} (i j : Fin n) :
    ∃ d : Fin n, ringRotate i d=j := by
  have hi := i.isLt
  have hj := j.isLt
  let d : Fin n := ⟨if i.val≤j.val then j.val-i.val else n+j.val-i.val, by split_ifs <;> omega⟩
  refine ⟨d,Fin.ext ?_⟩
  rw [ringRotate_val]
  dsimp only [d]
  split_ifs <;> omega

/-- Arbitrary sites (possibly equal): the projection of a blue edge between
    two pendant leaves is a directed adjacent pair in the original ring. -/
theorem Geometry.pendants_blue_parent_neighbor
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ k,v k∈A)
    (hred : ∀ k,dist (v k) (v (fnext k))=D)
    (i j : Fin n) {P Q : Plane} (hP : P∈A) (hQ : Q∈A)
    (hPn : ∀ k,P≠v k) (hQn : ∀ k,Q≠v k)
    (hrP : dist (v i) P=D) (hrQ : dist (v j) Q=D)
    (hPs : ∀ k,k≠i → dist P (v k)≤s)
    (hQs : ∀ k,k≠j → dist Q (v k)≤s)
    (hblue : dist P Q=s) : fnext i=j ∨ fnext j=i := by
  have hn : 0<n := by omega
  obtain ⟨d,hd⟩ := ringRotate_offset_to i j
  let w (k : Fin n) := v (ringRotate i k)
  let pt := ringPoint hn w
  let o : Fin n := ⟨0,hn⟩
  have ho : ringRotate i o=i := ringRotate_zero i o rfl
  have hI : Function.Injective w := hinj.comp (ringRotate_injective i)
  have hM (k : Fin n) : w k∈A := hmem _
  have hR (k : Fin n) : dist (w k) (w (fnext k))=D := by
    dsimp only [w]
    rw [ringRotate_keeps_fnext]
    exact hred _
  have h0 : pt 0=v i := by
    simp only [pt,ringPoint,Nat.zero_mod,w]
    exact congrArg v ho
  have hpD (k : Fin n) : pt k.val=w k := by
    have he : (⟨k.val%n,Nat.mod_lt _ hn⟩ : Fin n)=k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    change w _=w k
    rw [he]
  have hd' : pt d.val=v j := by rw [hpD d]; exact congrArg v hd
  have hhPs (k : ℕ) (hk : k<n) (hk0 : k≠0) : dist P (pt k)≤s := by
    let K : Fin n := ⟨k,hk⟩
    have he : pt k=w K := hpD K
    rw [he]
    apply hPs
    intro h
    have hKo : K=o := ringRotate_injective i (h.trans ho.symm)
    exact hk0 (congrArg Fin.val hKo)
  have hhQs (k : ℕ) (hk : k<n) (hkd : k≠d.val) : dist Q (pt k)≤s := by
    let K : Fin n := ⟨k,hk⟩
    have he : pt k=w K := hpD K
    rw [he]
    apply hQs
    intro h
    have hKd : K=d := ringRotate_injective i (h.trans hd.symm)
    exact hkd (congrArg Fin.val hKd)
  by_cases hzero : d.val=0
  · have hd0 : i=j := by rw [ringRotate_zero i d hzero] at hd; exact hd
    have hnot := G.pendants_same_parent_not_blue hn3 hI hM hR hP hQ
      (fun k => hPn _) (fun k => hQn _)
      (by rw [show ringPoint hn w 0=pt 0 from rfl,h0]; exact hrP)
      (by rw [show ringPoint hn w 0=pt 0 from rfl,h0,hd0]; exact hrQ)
      hhPs (fun k hk hk0 => hhQs k hk (by rw [hzero]; exact hk0))
    exact (hnot hblue).elim
  have hh := G.pendants_blue_short_step hn3 hOdd hI hM hR d.val (by omega) d.isLt hP hQ
    (fun k => hPn _) (fun k => hQn _)
    (by rw [show ringPoint hn w 0=pt 0 from rfl,h0]; exact hrP)
    (by rw [show ringPoint hn w d.val=pt d.val from rfl,hd']; exact hrQ)
    hhPs hhQs hblue
  rcases hh with hf | hf
  · left
    have he : fnext o=d := by
      apply Fin.ext
      change (0+1)%n=d.val
      rw [hf,Nat.mod_eq_of_lt (by omega : 0+1<n)]
    calc
      fnext i=fnext (ringRotate i o) := by rw [ho]
      _=ringRotate i (fnext o) := (ringRotate_keeps_fnext i o).symm
      _=j := by rw [he,hd]
  · right
    have he : fnext d=o := by
      apply Fin.ext
      change (d.val+1)%n=0
      have hh : d.val+1=n := by have h := d.isLt; omega
      rw [hh,Nat.mod_self]
    calc
      fnext j=fnext (ringRotate i d) := by rw [hd]
      _=ringRotate i (fnext d) := (ringRotate_keeps_fnext i d).symm
      _=i := by rw [he,ho]

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.pendants_blue_parent_neighbor


/- P132 B, canonical 0,d BLUE DOUBLE CONTACT from an outside no-red point.
   Append after checked P132BOddGeometryStage / BlueP132RingSteps and the
   same-side uncut helper uncut_red_path_even_of_same (pendant actual-step
   draft). This adapter uses the true permitted guard 2,2, not mere
   nonincidence. Offline draft; no computation or Lean check in this turn. -/

namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side Opposite long_pair_crosses_anchor_diameter)

/-- The actual H property is absence of red attachment to any ring vertex.
    For a distinct member, this yields the short radius, not merely ≤D. -/
theorem Geometry.no_red_exterior_short_to_ring
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn : 0<n)
    {v : Fin n → Plane} (hmem : ∀ i,v i∈A)
    (hp : p∈A) (hout : ∀ i,p≠v i) (hH : ∀ i,dist p (v i)≠D)
    (k : ℕ) : dist p (ringPoint hn v k)≤s := by
  let I : Fin n := ⟨k%n,Nat.mod_lt k hn⟩
  change dist p (v I)≤s
  have hdist : dist p (v I)∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr
      ⟨(p,v I),Finset.mem_offDiag.mpr ⟨hp,hmem I,hout I⟩,rfl⟩
  apply G.blue_max _ hdist
  exact lt_of_le_of_ne (G.pair_dist_le_diameter hp (hmem I)) (hH I)

private theorem p132_contact_sign_iff {a b p q : Plane}
    (H : Opposite a b p q) :
    (0<side a b p) ↔ ¬(0<side a b q) := by
  rcases H with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact ⟨fun _ => not_lt_of_ge hq.le,fun _ => hp⟩
  · exact ⟨fun h => ((not_lt_of_ge hp.le) h).elim,fun h => (h hq).elim⟩

/-- Number the ring from one of the two blue contacts. Each permitted
    red chord makes the two ring contacts lie on the same strict side
    because both are opposite the exterior point. Its complementary
    uncut arc has even length. A short even arc (2 or 4) follows from
    the separately checked combinatorial comparison theorem. -/
theorem Geometry.ring_double_contact_blue_even_step
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hp : p∈A) (hout : ∀ i,p≠v i) (hH : ∀ i,dist p (v i)≠D)
    (d : ℕ) (hd0 : 0<d) (hdn : d<n)
    (hBlue0 : dist p (ringPoint (by omega : 0<n) v 0)=s)
    (hBlued : dist p (ringPoint (by omega : 0<n) v d)=s) :
    d=2 ∨ d=4 ∨ n-d=2 ∨ n-d=4 := by
  have hn : 0<n := by omega
  have ht0 : 0≤t := by rw [←G.za]; exact dist_nonneg
  have hs0 : 0<s := ht0.trans_lt G.third_lt
  let pt := ringPoint hn v
  change dist p (pt 0)=s at hBlue0
  change dist p (pt d)=s at hBlued
  have h0P : dist (pt 0) p=s := (dist_comm (pt 0) p).trans hBlue0
  have hdP : dist (pt d) p=s := (dist_comm (pt d) p).trans hBlued
  have hWrap : pt n=pt 0 := ringPoint_wrap hn v
  have member (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hneq : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hneq
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have short {i j : ℕ} (hi : i<n) (hj : j<n) (h1 : i+1<j) (h2 : j+1<n+i) :
      dist (pt i) (pt j)≤s :=
    G.ring_points_short_interior hn hOdd hinj hmem hred hi hj h1 h2
  have hMod : (d+(n-d))%2=1 := by
    obtain ⟨m,hm⟩ := hOdd
    omega
  have compare (e : ℕ) (he : e+1<n)
      (h0a : dist (pt 0) (pt e)≤s) (h0b : dist (pt 0) (pt (e+1))≤s)
      (hda : dist (pt d) (pt e)≤s) (hdb : dist (pt d) (pt (e+1))≤s) :
      (0<side (pt e) (pt (e+1)) (pt 0)) ↔
        (0<side (pt e) (pt (e+1)) (pt d)) := by
    have hpa : dist p (pt e)≤s := G.no_red_exterior_short_to_ring hn hmem hp hout hH e
    have hpb : dist p (pt (e+1))≤s :=
      G.no_red_exterior_short_to_ring hn hmem hp hout hH (e+1)
    have o0 := long_pair_crosses_anchor_diameter
      (pt e) (pt (e+1)) (pt 0) p s D hs0 G.blue_lt (step e (by omega))
      h0a h0b hpa hpb h0P.ge
    have od := long_pair_crosses_anchor_diameter
      (pt e) (pt (e+1)) (pt d) p s D hs0 G.blue_lt (step e (by omega))
      hda hdb hpa hpb hdP.ge
    exact (p132_contact_sign_iff o0).trans (p132_contact_sign_iff od).symm
  apply BlueP132RingSteps.ring_double_contact_of_comparisons
    d (n-d) hd0 (by omega) hMod
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    have hC := compare i (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
      (by rw [dist_comm]; exact short (by omega) hdn (by omega) (by omega))
      (by rw [dist_comm]; exact short (by omega) hdn (by omega) (by omega))
    let w (k : ℕ) := pt (d+k)
    have hEnd : w (n-d)=pt 0 := by
      dsimp only [w]
      rw [show d+(n-d)=n by omega,hWrap]
    have hStart : w 0=pt d := by dsimp only [w]; rw [Nat.add_zero]
    have hSame :
        (0<side (pt i) (pt (i+1)) (w 0)) ↔
          (0<side (pt i) (pt (i+1)) (w (n-d))) := by
      rw [hStart,hEnd]
      exact hC.symm
    refine uncut_red_path_even_of_same A D
      (fun _ hpi _ hqi => G.pair_dist_le_diameter hpi hqi) _ _
      (member _) (member _) (distinct (by omega) (by omega) (by omega))
      (step i (by omega)) w (n-d) (fun k _ => member (d+k)) ?_ ?_ hSame
    · intro k hk
      dsimp only [w]
      by_cases h : d+k=n
      · rw [h,hWrap]
        exact ⟨distinct hn (by omega) (by omega),distinct hn (by omega) (by omega)⟩
      · exact ⟨distinct (by omega) (by omega) (by omega),
          distinct (by omega) (by omega) (by omega)⟩
    · intro k hk
      simpa only [w,Nat.add_assoc] using step (d+k) (by omega)
  · intro i Hi
    rcases Hi with ⟨hi1,hi2⟩
    let e := d+i
    have hdi : d+2≤e := by dsimp only [e]; omega
    have hen : e+3≤n := by dsimp only [e]; omega
    have hC := compare e (by omega)
      (short hn (by omega) (by omega) (by omega))
      (short hn (by omega) (by omega) (by omega))
      (short hdn (by omega) (by omega) (by omega))
      (short hdn (by omega) (by omega) (by omega))
    exact uncut_red_path_even_of_same A D
      (fun _ hpi _ hqi => G.pair_dist_le_diameter hpi hqi) _ _
      (member _) (member _) (distinct (by omega) (by omega) (by omega))
      (step e (by omega)) pt d (fun k _ => member k)
      (fun _ hk => ⟨distinct (by omega) (by omega) (by omega),
        distinct (by omega) (by omega) (by omega)⟩)
      (fun k hk => step k (by omega)) hC

end BlueP132V1Assembly


/- P132 B: transfer of the strict side along one A-centred red shell.
   Append after the arbitrary AxisFrame and its side lemmas. It uses
   sq_le_of_dist_le from the original BFrame. Offline draft, uncompiled. -/

namespace BlueP132BFrame
namespace AxisFrame

variable {a b : Plane} {D σ : ℝ}

theorem coordinates_injective (F : AxisFrame a b D σ) {u v : Plane}
    (hx : F.X u = F.X v) (hy : F.Y u = F.Y v) : u = v := by
  have hz : dist u v ^ 2 = 0 := by
    rw [← F.metric u v, hx, hy]
    simp [Sq]
  apply dist_eq_zero.mp
  by_contra h
  have hp : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  exact (ne_of_gt (sq_pos_of_pos hp)) hz

/-- If x sits strictly in the positive quadrant, then every point w other than
    b in the same A-centred D-circle and no farther from x than b sits strictly
    above the axis. Equality of the distance bound is allowed; w≠b is vital. -/
theorem shell_pos_of_le_anchor_gap (F : AxisFrame a b D σ) (hD : 0<D)
    {x w : Plane} (hx0 : 0<F.X x) (hy0 : 0<F.Y x)
    (hxD : dist x a=D) (hwD : dist w a=D) (hwb : w≠b)
    (hnear : dist w x ≤ dist b x) : 0<F.Y w := by
  have hxC := F.metric x a
  have hwC := F.metric w a
  simp only [Sq,F.Xa,F.Ya,sub_zero,hxD] at hxC
  simp only [Sq,F.Xa,F.Ya,sub_zero,hwD] at hwC
  have hXwle : F.X w ≤ D := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0<F.X w+D by linarith only [h,hD])
    nlinarith only [hwC,hp,sq_nonneg (F.Y w)]
  have hXwne : F.X w≠D := by
    intro hxe
    have hs : (F.Y w)^2=0 := by
      rw [hxe] at hwC
      nlinarith only [hwC]
    have hyw : F.Y w=0 := by
      have hm : F.Y w*F.Y w=0 := by simpa only [pow_two] using hs
      exact (mul_eq_zero.mp hm).elim id id
    exact hwb (F.coordinates_injective (hxe.trans F.Xb.symm)
      (hyw.trans F.Yb.symm))
  have hXw : F.X w<D := lt_of_le_of_ne hXwle hXwne
  by_contra! hyw
  have hp := mul_pos hx0 (sub_pos.mpr hXw)
  have hn := mul_nonpos_of_nonneg_of_nonpos hy0.le hyw
  have hc := sq_le_of_dist_le hnear
  rw [← F.metric w x,← F.metric b x] at hc
  simp only [Sq,F.Xb,F.Yb] at hc
  nlinarith only [hc,hwC,hp,hn]

/-- The shell extremality input is precisely the one needed here. A caller
    with Geometry.red_shell_onward_contact_is_extreme may obtain hMax from
    that lemma, without modifying this local metric argument. -/
theorem old_neighbor_same_side_of_shell_max (F : AxisFrame a b D σ)
    (hD : 0<D) (hσ : σ=1 ∨ σ=-1) {A : Finset Plane} {x w : Plane}
    (hx0 : 0<F.X x) (hy0 : 0<F.Y x) (hxD : dist x a=D)
    (hwA : w∈A) (hwD : dist w a=D) (hwb : w≠b)
    (hMax : ∀ q∈A, dist q a=D → dist q x≤dist b x) :
    0 < F.Y w ∧ 0 < axisDet a b x * axisDet a b w := by
  have hw := F.shell_pos_of_le_anchor_gap hD hx0 hy0 hxD hwD hwb
    (hMax w hwA hwD)
  exact ⟨hw,(F.same_side hD hσ x w).mp (mul_pos hy0 hw)⟩

end AxisFrame
end BlueP132BFrame


namespace BlueP132V1Assembly
open scoped Classical BigOperators
open BlueP132RingCharges (available available_plus_active_le)

/-- Once each allowed interface contains at most one oriented internal edge,
    assigning each such edge to an interface bounds their number. -/
theorem innerUp_card_le_interfaces
    {A T : Finset Plane} {s : ℝ} {V : Type*} [DecidableEq V]
    (I : Finset V) (occupies : Pairs → V → Prop)
    (hcover : ∀ p ∈ innerUp A T s, ∃ j ∈ I, occupies p j)
    (hunique : ∀ p ∈ innerUp A T s, ∀ q ∈ innerUp A T s,
      ∀ j, occupies p j → occupies q j → p = q) :
    (innerUp A T s).card ≤ I.card := by
  classical
  let E := innerUp A T s
  let f (p : Pairs) := if h : p ∈ E then some (Classical.choose (hcover p h)) else none
  let I' := I.image (fun j => some j)
  have hc : I'.card = I.card := Finset.card_image_of_injective _ (Option.some_injective V)
  rw [←hc]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    change p ∈ E at hp
    have hh := Classical.choose_spec (hcover p hp)
    change f p ∈ I'
    simpa only [f,dite_eq_left hp,I'] using
      (Finset.mem_image.mpr ⟨_,hh.1,rfl⟩ : some (Classical.choose (hcover p hp)) ∈ I')
  · intro p hp q hq he
    change p ∈ E at hp
    change q ∈ E at hq
    have hh := Classical.choose_spec (hcover p hp)
    have hh' := Classical.choose_spec (hcover q hq)
    have he' : Classical.choose (hcover p hp) = Classical.choose (hcover q hq) := by
      exact Option.some.inj (by simpa only [f,dite_eq_left hp,dite_eq_left hq] using he)
    rw [← he'] at hh'
    exact hunique p hp q hq _ hh.2 hh'.2

/-- End of the odd-ring count. The remaining supplied hypotheses are
    exactly the geometric edge placement and active-center witnesses. -/
theorem Geometry.odd_ring_budget_from_ledger
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hodd : HasOddRedCycle A D)
    {V : Type*} [Fintype V] [DecidableEq V]
    (next : Equiv.Perm V) (active occupied pendant : Finset V) (L R : V → Plane)
    (occupies : Pairs → V → Prop)
    (hPendant : ∀ i ∈ pendant, i ∈ occupied ∨ next i ∈ occupied)
    (hRight : ∀ i ∈ pendant, i ∈ occupied → next i ∉ occupied → next (next i) ∉ active)
    (hSize : Fintype.card V+occupied.card≤(redIncident A D).card)
    (hcover : ∀ p ∈ innerUp A (redIncident A D) s,
      ∃ j ∈ available next active pendant, occupies p j)
    (hunique : ∀ p ∈ innerUp A (redIncident A D) s, ∀ q ∈ innerUp A (redIncident A D) s,
      ∀ j, occupies p j → occupies q j → p = q)
    (hdegs : ∀ q ∈ A \ redIncident A D, (neighborsAt (redIncident A D) s q).card≤2)
    (hcenters : ∀ q ∈ A \ redIncident A D, (neighborsAt (redIncident A D) s q).card=2 →
      ∃ j ∈ active, L j≠R j ∧ L j∈neighborsAt (redIncident A D) s q ∧
        R j∈neighborsAt (redIncident A D) s q) :
    (blueUp A s).card < A.card := by
  classical
  let T := redIncident A D
  let Y := A \ T
  have hz : z ∈ Y := G.center_red_isolated
  have hT : T ⊆ A := Finset.filter_subset _ _
  have hY : Y ⊆ A := Finset.sdiff_subset
  have hPart : T ∪ Y = A := Finset.union_sdiff_of_subset hT
  have hDis : Disjoint T Y := Finset.disjoint_sdiff
  have hOut (p : Plane) (hp : p∈Y) (q : Plane) (hq : q∈Y) : dist p q ≠ s :=
    ne_of_lt (G.odd_ring_red_isolated_no_blue hodd hp hq)
  have hBlue := blueUp_le_internal_add_cross s hPart hDis hOut
  have hCross := G.odd_ring_exterior_count_of_centers hT hY hz active L R hdegs hcenters
  rw [crossEdges_card] at hBlue
  have hInner := innerUp_card_le_interfaces (available next active pendant) occupies hcover hunique
  have hAvailable := available_plus_active_le next active occupied pendant hPendant hRight
  have hcard : A.card = T.card+Y.card := by rw [← hPart,Finset.card_union_of_disjoint hDis]
  have hyPos := Finset.card_pos.mpr ⟨z,hz⟩
  change (innerUp A T s).card ≤ _ at hInner
  change _ ≤ T.card at hSize
  omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.odd_ring_budget_from_ledger


/- Odd-ring type-2 contact gap. Append after the arbitrary-chord AxisFrame.
   The wrapper is independent of the argument that supplies the side.
   In fact the lower bound needs neither the second red neighbor nor qA≤s. -/
namespace BlueP132BFrame

/-- Baseline (0,0)--(D,0), q at distance s from its right endpoint, r at
    distance s from its left endpoint. Their vertical coordinates have
    opposite weak signs. The last hypothesis is the reverse triangle bound
    on q's distance from the left endpoint. -/
theorem opposite_blue_anchor_sq_gap
    {D s qx qy rx ry : ℝ} (hD : 0<D) (hs : 0<s) (hsD : s<D)
    (hq : Sq qx qy D 0=s^2) (hr : Sq rx ry 0 0=s^2)
    (hside : qy*ry≤0) (hRad : (D-s)^2≤qx^2+qy^2) :
    (2*s-D)^2≤Sq qx qy rx ry := by
  let R : ℝ := qx^2+qy^2
  have hR : 0≤R := add_nonneg (sq_nonneg qx) (sq_nonneg qy)
  have hRad' : (D-s)^2≤R := hRad
  have hEq : 2*D*qx=R+D^2-s^2 := by
    unfold Sq at hq
    dsimp only [R]
    nlinarith only [hq]
  have hRx : rx≤s := by
    by_contra! hbad
    have hsum : 0<rx+s := by linarith only [hbad,hs]
    have hprod := mul_pos (sub_pos.mpr hbad) hsum
    unfold Sq at hr
    nlinarith only [hr,hprod,sq_nonneg ry]
  have hQx : 0≤qx := by
    by_contra! hbad
    have hprod := mul_neg_of_pos_of_neg (show 0<2*D by linarith only [hD]) hbad
    have hsum : 0<D+s := add_pos hD hs
    nlinarith only [hEq,hR,hprod,mul_pos (sub_pos.mpr hsD) hsum]
  have hBase : R+s^2-2*s*qx≤Sq qx qy rx ry := by
    have hprod := mul_nonneg (sub_nonneg.mpr hRx) hQx
    unfold Sq at hr ⊢
    dsimp only [R]
    nlinarith only [hr,hprod,hside]
  have hIdentity :
      D*(R+s^2-2*s*qx-(2*s-D)^2)=(D-s)*(R-(D-s)^2) := by
    linear_combination -s*hEq
  have hBaseLower : (2*s-D)^2≤R+s^2-2*s*qx := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg hD (sub_neg.mpr hbad)
    have hnonneg := mul_nonneg (sub_nonneg.mpr hsD.le) (sub_nonneg.mpr hRad')
    exact (not_lt_of_ge hnonneg) (hIdentity ▸ hneg)
  exact hBaseLower.trans hBase

/-- Frame form: the signed height product alone is sufficient. -/
theorem AxisFrame.opposite_blue_anchor_lower_bound
    {a b : Plane} {D σ : ℝ} (F : AxisFrame a b D σ)
    {s : ℝ} (hD : 0<D) (hs : 0<s) (hsD : s<D)
    {q r : Plane} (hab : dist a b=D)
    (hqb : dist q b=s) (hra : dist r a=s)
    (hside : F.Y q*F.Y r≤0) :
    2*s-D≤dist q r := by
  by_cases hL : 0≤2*s-D
  · have hreverse : D-s≤dist q a := by
      have h := dist_triangle a q b
      rw [hab,hqb,dist_comm a q] at h
      linarith only [h]
    have hRad : (D-s)^2≤(F.X q)^2+(F.Y q)^2 := by
      have hsum : 0≤dist q a+(D-s) := add_nonneg dist_nonneg (sub_nonneg.mpr hsD.le)
      have hprod := mul_nonneg (sub_nonneg.mpr hreverse) hsum
      have he := F.metric q a
      rw [F.Xa,F.Ya] at he
      unfold Sq at he
      nlinarith only [he,hprod]
    have hq : Sq (F.X q) (F.Y q) D 0=s^2 := by
      simpa only [F.Xb,F.Yb,hqb] using F.metric q b
    have hr : Sq (F.X r) (F.Y r) 0 0=s^2 := by
      simpa only [F.Xa,F.Ya,hra] using F.metric r a
    have hsq := opposite_blue_anchor_sq_gap hD hs hsD hq hr hside hRad
    rw [F.metric q r] at hsq
    by_contra! hbad
    have hsum : 0<(2*s-D)+dist q r := by
      have h0 : 0≤dist q r := dist_nonneg
      linarith only [hbad,h0]
    have hprod := mul_pos (sub_pos.mpr hbad) hsum
    nlinarith only [hsq,hprod]
  · exact (le_of_not_ge hL).trans dist_nonneg

/-- Orientation-free, raw determinant sign formulation for cyclic proofs.
    The reflected choices produce the same product; one may simply choose σ=1. -/
theorem type2_blue_opposite_lower_bound
    {a b q r : Plane} {D s : ℝ} (hD : 0<D) (hs : 0<s) (hsD : s<D)
    (hab : dist a b=D) (hqb : dist q b=s) (hra : dist r a=s)
    (hside : axisDet a b q*axisDet a b r<0) : 2*s-D≤dist q r := by
  let F := AxisFrame.make a b D 1 hD hab (Or.inl rfl)
  have hy : F.Y q*F.Y r<0 := (F.opp_side hD (Or.inl rfl) q r).mpr hside
  exact F.opposite_blue_anchor_lower_bound hD hs hsD hab hqb hra hy.le

end BlueP132BFrame

namespace BlueP132V1Assembly

/-- The type-2 separation on the actual planar configuration. Strict
    opposite sides can be discharged by a chosen red-edge line comparison. -/
theorem Geometry.type2_blue_opposite_gt_third
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b)
    {p c q r : Plane} (hpc : dist p c=D) (hqc : dist q c=s) (hrp : dist r p=s)
    (hside : BlueP132BFrame.axisDet p c q*BlueP132BFrame.axisDet p c r<0) :
    t<dist q r := by
  have ht : 0≤t := by rw [← G.za]; exact dist_nonneg
  have hs := ht.trans_lt G.third_lt
  have hD := hs.trans G.blue_lt
  exact (show t<2*s-D by linarith only [G.gap]).trans_le
    (BlueP132BFrame.type2_blue_opposite_lower_bound hD hs G.blue_lt hpc hqc hrp hside)

/-- Direct adapter for the already-checked half-lens and red crossing interface. -/
theorem Geometry.type2_blue_opposite_gt_third_of_opposite
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b)
    {p c q r : Plane} (hpc : dist p c=D) (hqc : dist q c=s) (hrp : dist r p=s)
    (hop : BlueP132UniqueD.Opposite p c q r) : t<dist q r := by
  apply G.type2_blue_opposite_gt_third hpc hqc hrp
  rcases hop with ⟨hq,hr⟩ | ⟨hq,hr⟩
  · exact mul_neg_of_pos_of_neg hq hr
  · exact mul_neg_of_neg_of_pos hq hr

end BlueP132V1Assembly

#print axioms BlueP132BFrame.type2_blue_opposite_lower_bound
#print axioms BlueP132V1Assembly.Geometry.type2_blue_opposite_gt_third_of_opposite
namespace BlueP132BFrame
open BlueP132UniqueD (side Opposite)

theorem two_short_contacts_same_side_as_other_red
    {a b c q : Plane} {D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hsD : s < D)
    (hab : dist a b=D) (hac : dist c a=D) (hcb : c≠b)
    (hqb : dist q b=s) (hqc : dist q c=s) :
    0 < side a b q * side a b c := by
  let F := AxisFrame.make a b D 1 hD hab (Or.inl rfl)
  have hC : (F.X c)^2+(F.Y c)^2=D^2 := by
    simpa [Sq,F.Xa,F.Ya,hac] using F.metric c a
  have hU : F.X c<D := by
    by_contra! hh
    have hp : F.X c = D := by
      by_contra hn
      have hlt := lt_of_le_of_ne hh (Ne.symm hn)
      have hm := mul_pos (sub_pos.mpr hlt) (by linarith only [hD,hlt] : 0 < F.X c+D)
      nlinarith only [hC,hm,sq_nonneg (F.Y c)]
    have hYsq : (F.Y c)^2=0 := by rw [hp] at hC; linarith only [hC]
    have hY : F.Y c=0 := by
      rw [pow_two] at hYsq
      exact (mul_eq_zero.mp hYsq).elim id id
    have he : dist c b ^ 2 = 0 := by
      simpa [Sq,hp,hY,F.Xb,F.Yb] using (F.metric c b).symm
    rw [pow_two] at he
    exact hcb (dist_eq_zero.mp ((mul_eq_zero.mp he).elim id id))
  have hqB : (F.X q-D)^2+(F.Y q)^2=s^2 := by
    simpa [Sq,F.Xb,F.Yb,hqb] using F.metric q b
  have hqC : (F.X q-F.X c)^2+(F.Y q-F.Y c)^2=s^2 := by
    simpa [Sq,hqc] using F.metric q c
  have hQ : 0 < F.X q := by
    by_contra! h
    have h₁:= mul_nonpos_of_nonneg_of_nonpos hD.le h
    have h₂:= mul_pos (sub_pos.mpr hsD) (by linarith only [hD,hs] : 0 < D+s)
    nlinarith only [h₁,h₂,hqB,sq_nonneg (F.X q),sq_nonneg (F.Y q)]
  have hCross : F.Y q*F.Y c=F.X q*(D-F.X c) := by nlinarith only [hC,hqB,hqC]
  have hpos : 0 < F.Y q*F.Y c := hCross.symm ▸ mul_pos hQ (sub_pos.mpr hU)
  exact (F.same_side hD (Or.inl rfl) q c).mp hpos

theorem opposite_via_same_side {a b q c r : Plane}
    (hsame : 0 < side a b q*side a b c) (hopp : Opposite a b c r) :
    Opposite a b q r := by
  rcases hopp with ⟨hc,hr⟩ | ⟨hc,hr⟩
  · refine Or.inl ⟨?_,hr⟩
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hc.le)) hsame
  · refine Or.inr ⟨?_,hr⟩
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h hc.le)) hsame

end BlueP132BFrame

namespace BlueP132V1Assembly
open BlueP132UniqueD (Opposite)

/-- For an exterior vertex q with its two type-2 blue contacts, a third
    short point r on the other side from the second red child must be
    blue to q, provided q has no diameter edge to r. -/
theorem Geometry.type2_other_side_forces_blue
    {A : Finset Plane} {D s t : ℝ} {z a b c B C q r : Plane}
    (G : Geometry A D s t z a b) (hq : q ∈ A) (hr : r ∈ A)
    (hAB : dist c B=D) (hAC : dist C c=D) (hCB : C≠B)
    (hqB : dist q B=s) (hqC : dist q C=s) (hrA : dist r c=s)
    (hopp : Opposite c B C r) (hno : dist q r≠D) :
    dist q r=s := by
  have hh := BlueP132BFrame.two_short_contacts_same_side_as_other_red
    (positive_radius G.diam_mem) (positive_radius G.blue_mem) G.blue_lt hAB hAC hCB hqB hqC
  have hoop := BlueP132BFrame.opposite_via_same_side hh hopp
  have hgt : t < dist q r := G.type2_blue_opposite_gt_third_of_opposite hAB hqB hrA hoop
  have hneq : q≠r := by
    intro he
    rw [he,dist_self] at hgt
    exact (not_lt_of_ge (positive_radius G.third_mem).le) hgt
  have hle := G.non_diameter_dist_le_blue hq hr hneq hno
  by_contra hn
  have hlt := lt_of_le_of_ne hle hn
  exact ((not_le_of_gt hgt) (G.sub_blue_dist_le_third hq hr hlt))

end BlueP132V1Assembly

#print axioms BlueP132BFrame.two_short_contacts_same_side_as_other_red
#print axioms BlueP132V1Assembly.Geometry.type2_other_side_forces_blue
/- P132 type-4 actual ring geometry. Append after checked ring-point
   comparisons; P132 H-short adapter; and BlueP132TypeFour's axis wrapper.
   Offline draft: no new scalar or probabilistic assumptions. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (Opposite diam_pair_strict_sides long_pair_crosses_anchor_diameter)

/-- Number the red ring from the omitted middle vertex A. Then
    P=v_(n-2), B=v_(n-1), C=v_1, Q=v_2. An exterior no-red point
    blue to P,Q is precisely the forbidden type 4. -/
theorem Geometry.ring_exterior_type4_at_zero_impossible
    {S : Finset Plane} {D s t : ℝ} {z a b W : Plane}
    (G : Geometry S D s t z a b) {n : ℕ} (hn5 : 5≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈S)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hW : W∈S) (hout : ∀ i,W≠v i) (hH : ∀ i,dist W (v i)≠D)
    (hWP : dist W (ringPoint (by omega : 0<n) v (n-2))=s)
    (hWQ : dist W (ringPoint (by omega : 0<n) v 2)=s) : False := by
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  change dist W (pt (n-2))=s at hWP
  change dist W (pt 2)=s at hWQ
  have ht0 : 0≤t := by rw [←G.za]; exact dist_nonneg
  have hs0 : 0<s := ht0.trans_lt G.third_lt
  have hD : 0<D := hs0.trans G.blue_lt
  have member (i : ℕ) : pt i∈S := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hij : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hij
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have hWrap : pt n=pt 0 := ringPoint_wrap hn v
  have short {i j : ℕ} (hi : i<n) (hj : j<n) (h1 : i+1<j) (h2 : j+1<n+i) :
      dist (pt i) (pt j)≤s :=
    G.ring_points_short_interior hn hOdd hinj hmem hred hi hj h1 h2
  have Wshort (i : ℕ) : dist W (pt i)≤s :=
    G.no_red_exterior_short_to_ring hn hmem hW hout hH i
  have hAB : dist (pt 0) (pt (n-1))=D := by
    have h := step (n-1) (by omega)
    rw [show n-1+1=n by omega,hWrap] at h
    exact (dist_comm _ _).trans h
  have hCA : dist (pt 1) (pt 0)=D := (dist_comm _ _).trans (step 0 hn)
  have hPA : dist (pt (n-2)) (pt 0)≤s := by
    rw [dist_comm]
    exact short hn (by omega) (by omega) (by omega)
  have hPB : dist (pt (n-2)) (pt (n-1))=D := by
    simpa only [show n-2+1=n-1 by omega] using step (n-2) (by omega)
  have hPC : dist (pt (n-2)) (pt 1)≤s := by
    rw [dist_comm]
    exact short (by omega) (by omega) (by omega) (by omega)
  have hQA : dist (pt 2) (pt 0)≤s := by
    rw [dist_comm]
    exact short hn (by omega) (by omega) (by omega)
  have hQC : dist (pt 2) (pt 1)=D := (dist_comm _ _).trans (step 1 (by omega))
  have hQB : dist (pt 2) (pt (n-1))≤s :=
    short (by omega) (by omega) (by omega) (by omega)
  have redOpp {i j k l : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (hl : l<n)
      (hij : i≠j) (hki : k≠i) (hkj : k≠j) (hli : l≠i) (hlj : l≠j)
      (hijR : dist (pt i) (pt j)=D) (hklR : dist (pt k) (pt l)=D) :
      Opposite (pt i) (pt j) (pt k) (pt l) :=
    diam_pair_strict_sides (pt i) (pt j) (pt k) (pt l) D
      (distinct hi hj hij) (distinct hk hi hki) (distinct hk hj hkj)
      (distinct hl hi hli) (distinct hl hj hlj) hijR hklR
      (G.pair_dist_le_diameter (member k) (member i))
      (G.pair_dist_le_diameter (member k) (member j))
      (G.pair_dist_le_diameter (member l) (member i))
      (G.pair_dist_le_diameter (member l) (member j))
  have ABred : Opposite (pt 0) (pt (n-1)) (pt 1) (pt 2) :=
    redOpp hn (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hAB (step 1 (by omega))
  have ACred : Opposite (pt 0) (pt 1) (pt (n-1)) (pt (n-2)) :=
    redOpp hn (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (step 0 hn) ((dist_comm _ _).trans hPB)
  have ABblue : Opposite (pt 0) (pt (n-1)) W (pt 2) :=
    long_pair_crosses_anchor_diameter (pt 0) (pt (n-1)) W (pt 2) s D hs0 G.blue_lt
      hAB (Wshort 0) (Wshort (n-1)) hQA hQB hWQ.ge
  have ACblue : Opposite (pt 0) (pt 1) W (pt (n-2)) :=
    long_pair_crosses_anchor_diameter (pt 0) (pt 1) W (pt (n-2)) s D hs0 G.blue_lt
      (step 0 hn) (Wshort 0) (Wshort 1) hPA hPC hWP.ge
  exact BlueP132TypeFour.exterior_type4_impossible hD hs0 G.blue_lt
    hAB hCA hPA hPB hPC hQA hQC hQB (Wshort 0)
    ((dist_comm _ _).trans hWP) ((dist_comm _ _).trans hWQ)
    ABred ABblue ACred ACblue

/-- Canonical blue contacts at original positions 0,d cannot have
    either directed separation 4. The two directions use different
    midpoint rotations, so the n=5 wrap is covered explicitly. -/
theorem Geometry.ring_exterior_double_not_four
    {S : Finset Plane} {D s t : ℝ} {z a b W : Plane}
    (G : Geometry S D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈S)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hW : W∈S) (hout : ∀ i,W≠v i) (hH : ∀ i,dist W (v i)≠D)
    (d : ℕ) (hd0 : 0<d) (hdn : d<n)
    (hW0 : dist W (ringPoint (by omega : 0<n) v 0)=s)
    (hWd : dist W (ringPoint (by omega : 0<n) v d)=s) :
    d≠4 ∧ n-d≠4 := by
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  change dist W (pt 0)=s at hW0
  change dist W (pt d)=s at hWd
  have rotate_do (c : Fin n) (hn5 : 5≤n)
      (hP : dist W (v (ringRotate c ⟨n-2,by omega⟩))=s)
      (hQ : dist W (v (ringRotate c ⟨2,by omega⟩))=s) : False := by
    let w (i : Fin n) := v (ringRotate c i)
    have hI : Function.Injective w := hinj.comp (ringRotate_injective c)
    have hM (i : Fin n) : w i∈S := hmem _
    have hR (i : Fin n) : dist (w i) (w (fnext i))=D := by
      dsimp only [w]
      rw [ringRotate_keeps_fnext]
      exact hred _
    refine G.ring_exterior_type4_at_zero_impossible hn5 hOdd hI hM hR hW
      (fun _ => hout _) (fun _ => hH _) ?_ ?_
    · simpa only [ringPoint,w,Nat.mod_eq_of_lt (by omega : n-2<n)] using hP
    · simpa only [ringPoint,w,Nat.mod_eq_of_lt (by omega : 2<n)] using hQ
  have atVal (c k : Fin n) (j : ℕ) (hj : j<n)
      (he : (ringRotate c k).val=j) : v (ringRotate c k)=pt j := by
    have h : ringRotate c k=(⟨j, hj⟩ : Fin n) := Fin.ext he
    rw [h]
    simp only [pt,ringPoint,Nat.mod_eq_of_lt hj]
  constructor
  · intro hd
    have hn5 : 5≤n := by omega
    let c : Fin n := ⟨2,by omega⟩
    refine rotate_do c hn5 ?_ ?_
    · have he : (ringRotate c (⟨n-2,by omega⟩ : Fin n)).val=0 := by
        rw [ringRotate_val]
        change (if 2+(n-2)<n then 2+(n-2) else 2+(n-2)-n)=0
        rw [if_neg (by omega : ¬2+(n-2)<n)]
        omega
      rw [atVal c _ 0 hn he]
      exact hW0
    · have he : (ringRotate c (⟨2,by omega⟩ : Fin n)).val=d := by
        rw [ringRotate_val]
        change (if 2+2<n then 2+2 else 2+2-n)=d
        rw [if_pos (by omega : 2+2<n)]
        omega
      rw [atVal c _ d hdn he]
      exact hWd
  · intro hd
    have hn5 : 5≤n := by omega
    let c : Fin n := ⟨n-2,by omega⟩
    refine rotate_do c hn5 ?_ ?_
    · have he : (ringRotate c (⟨n-2,by omega⟩ : Fin n)).val=d := by
        rw [ringRotate_val]
        change (if n-2+(n-2)<n then n-2+(n-2) else n-2+(n-2)-n)=d
        rw [if_neg (by omega : ¬n-2+(n-2)<n)]
        omega
      rw [atVal c _ d hdn he]
      exact hWd
    · have he : (ringRotate c (⟨2,by omega⟩ : Fin n)).val=0 := by
        rw [ringRotate_val]
        change (if n-2+2<n then n-2+2 else n-2+2-n)=0
        rw [if_neg (by omega : ¬n-2+2<n)]
        omega
      rw [atVal c _ 0 hn he]
      exact hW0

/-- Combined with the strictly checked short even step, all exterior
    doubles are really type 2. -/
theorem Geometry.ring_exterior_double_type_two
    {S : Finset Plane} {D s t : ℝ} {z a b W : Plane}
    (G : Geometry S D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈S)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (hW : W∈S) (hout : ∀ i,W≠v i) (hH : ∀ i,dist W (v i)≠D)
    (d : ℕ) (hd0 : 0<d) (hdn : d<n)
    (hW0 : dist W (ringPoint (by omega : 0<n) v 0)=s)
    (hWd : dist W (ringPoint (by omega : 0<n) v d)=s) : d=2 ∨ n-d=2 := by
  have h := G.ring_double_contact_blue_even_step hn3 hOdd hinj hmem hred hW hout hH d hd0 hdn hW0 hWd
  have no := G.ring_exterior_double_not_four hn3 hOdd hinj hmem hred hW hout hH d hd0 hdn hW0 hWd
  omega

end BlueP132V1Assembly
namespace BlueP132V1Assembly

theorem ringRotate_comm {n : ℕ} (i j : Fin n) : ringRotate i j = ringRotate j i := by
  apply Fin.ext
  simp only [ringRotate_val,Nat.add_comm i.val j.val]

theorem ringRotate_exists_nonzero {n : ℕ} (i j : Fin n) (hne : i≠j) :
    ∃ d : Fin n, 0<d.val ∧ ringRotate i d=j := by
  obtain ⟨d,h⟩ := Finite.surjective_of_injective (ringRotate_injective i) j
  refine ⟨d,?_ ,h⟩
  by_contra! hd
  have he : d.val=0 := by omega
  exact hne ((ringRotate_zero i d he).symm.trans h)

noncomputable def ringNextPerm {n : ℕ} (hn : 1<n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (ringRotate (⟨1,hn⟩ : Fin n))
    ⟨ringRotate_injective _,Finite.surjective_of_injective (ringRotate_injective _)⟩

theorem ringNextPerm_apply {n : ℕ} (hn : 1<n) (i : Fin n) : ringNextPerm hn i=fnext i := by
  change ringRotate (⟨1,hn⟩ : Fin n) i = fnext i
  rw [ringRotate_comm]
  exact ringRotate_one i _ rfl

theorem ringRotate_eq_iterate {n : ℕ} (i : Fin n) :
    ∀ k : ℕ, ∀ hk : k<n, ringRotate i ⟨k,hk⟩=(fnext^[k]) i := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ringRotate_zero i ⟨0,hk⟩ rfl
  | succ k ih =>
    intro hk
    have h₀ : k<n := by omega
    rw [ringRotate_step i ⟨k,h₀⟩ ⟨k.succ,hk⟩ rfl,ih h₀]
    exact (Function.iterate_succ_apply' fnext k i).symm

theorem ringRotate_two {n : ℕ} (i d : Fin n) (hd : d.val=2) :
    ringRotate i d=fnext (fnext i) := by
  have he := ringRotate_eq_iterate i d.val d.isLt
  have hm : (⟨d.val,d.isLt⟩ : Fin n)=d := Fin.ext rfl
  rw [hm] at he
  refine he.trans ?_
  rw [hd] <;> rfl

theorem ringRotate_three {n : ℕ} (i d : Fin n) (hd : d.val=3) :
    ringRotate i d=fnext (fnext (fnext i)) := by
  have he := ringRotate_eq_iterate i d.val d.isLt
  have hm : (⟨d.val,d.isLt⟩ : Fin n)=d := Fin.ext rfl
  rw [hm] at he
  refine he.trans ?_
  rw [hd] <;> rfl

theorem short_even_two_gives_center {n : ℕ} (hn : 1<n) (i d : Fin n)
    (hd0 : 0<d.val) (hd : d.val=2 ∨ n-d.val=2) :
    ∃ c : Fin n, (ringNextPerm hn).symm c=i ∧ ringNextPerm hn c=ringRotate i d ∨
      (ringNextPerm hn).symm c=ringRotate i d ∧ ringNextPerm hn c=i := by
  let N := ringNextPerm hn
  rcases hd with hd|hd
  · refine ⟨N i,Or.inl ⟨N.symm_apply_apply i,?_⟩⟩
    change N (N i)=ringRotate i d
    rw [ringNextPerm_apply,ringNextPerm_apply,ringRotate_two i d hd]
  · let j := ringRotate i d
    let e : Fin n := ⟨n-d.val,by have h := d.isLt; omega⟩
    have he : ringRotate j e=i := ringRotate_complement i d hd0
    have he' : e.val=2 := hd
    refine ⟨N j,Or.inr ⟨N.symm_apply_apply j,?_⟩⟩
    change N (N j)=i
    rw [ringNextPerm_apply,ringNextPerm_apply,← ringRotate_two j e he']
    exact he

theorem short_step_three_gives_interface {n : ℕ} (hn : 1<n) (i d : Fin n)
    (hd0 : 0<d.val) (hd : d.val=3 ∨ n-d.val=3) :
    ∃ c : Fin n,
      ((ringNextPerm hn).symm c=i ∧ ringNextPerm hn (ringNextPerm hn c)=ringRotate i d) ∨
      ((ringNextPerm hn).symm c=ringRotate i d ∧ ringNextPerm hn (ringNextPerm hn c)=i) := by
  let N := ringNextPerm hn
  rcases hd with hd|hd
  · refine ⟨N i,Or.inl ⟨N.symm_apply_apply i,?_⟩⟩
    change N (N (N i))=ringRotate i d
    rw [ringNextPerm_apply,ringNextPerm_apply,ringNextPerm_apply,ringRotate_three i d hd]
  · let j := ringRotate i d
    let e : Fin n := ⟨n-d.val,by have h := d.isLt; omega⟩
    have he : ringRotate j e=i := ringRotate_complement i d hd0
    have he' : e.val=3 := hd
    refine ⟨N j,Or.inr ⟨N.symm_apply_apply j,?_⟩⟩
    change N (N (N j))=i
    rw [ringNextPerm_apply,ringNextPerm_apply,ringNextPerm_apply,← ringRotate_three j e he']
    exact he

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.short_even_two_gives_center
#print axioms BlueP132V1Assembly.short_step_three_gives_interface
namespace BlueP132V1Assembly
open scoped Classical

structure RedRing (A : Finset Plane) (D : ℝ) where
  n : ℕ
  large : 3 ≤ n
  odd : Odd n
  v : Fin n → Plane
  distinct : Function.Injective v
  member : ∀ i, v i∈A
  red : ∀ i, dist (v i) (v (fnext i))=D

namespace RedRing

variable {A : Finset Plane} {D : ℝ} (R : RedRing A D)

noncomputable def carrier : Finset Plane := Finset.univ.image R.v
noncomputable def next : Equiv.Perm (Fin R.n) := ringNextPerm (by have h := R.large; omega)

theorem next_apply (i : Fin R.n) : R.next i=fnext i := ringNextPerm_apply _ _

theorem next_red (i : Fin R.n) : dist (R.v i) (R.v (R.next i))=D := by
  rw [R.next_apply]
  exact R.red i

theorem prev_red (i : Fin R.n) : dist (R.v (R.next.symm i)) (R.v i)=D := by
  have h := R.next_red (R.next.symm i)
  rwa [R.next.apply_symm_apply] at h

theorem v_mem (i : Fin R.n) : R.v i ∈ R.carrier :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem mem_as_v {p : Plane} (hp : p∈R.carrier) : ∃ i, R.v i=p := by
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp hp
  exact ⟨i,h⟩

theorem carrier_subset : R.carrier ⊆ A := by
  intro p hp
  obtain ⟨i,rfl⟩ := R.mem_as_v hp
  exact R.member i

theorem carrier_card : R.carrier.card=R.n := by
  simp only [carrier,Finset.card_image_of_injective _ R.distinct,Finset.card_univ,Fintype.card_fin]

include R in
theorem carries_as_odd : HasOddRedCycle A D := ⟨R.n,R.large,R.odd,R.v,R.distinct,R.member,R.red⟩

theorem next_ne (i : Fin R.n) : R.next i≠i := by
  let u : Fin R.n := ⟨1,by have h := R.large; omega⟩
  let z : Fin R.n := ⟨0,by have h := R.large; omega⟩
  intro h
  have hh : ringRotate i u=ringRotate i z := by
    rw [ringRotate_one i u rfl,ringRotate_zero i z rfl,← R.next_apply]
    exact h
  have hw : u.val=z.val := congrArg Fin.val (ringRotate_injective i hh)
  norm_num [u,z] at hw

theorem next_two_ne (i : Fin R.n) : R.next (R.next i)≠i := by
  let u : Fin R.n := ⟨2,by have h := R.large; omega⟩
  let z : Fin R.n := ⟨0,by have h := R.large; omega⟩
  intro h
  have hh : ringRotate i u=ringRotate i z := by
    rw [ringRotate_two i u rfl,ringRotate_zero i z rfl,← R.next_apply,← R.next_apply]
    exact h
  have hw : u.val=z.val := congrArg Fin.val (ringRotate_injective i hh)
  norm_num [u,z] at hw

theorem prev_next_ne (i : Fin R.n) : R.next.symm i≠R.next i := by
  intro h
  have he := congrArg R.next h
  rw [R.next.apply_symm_apply] at he
  exact R.next_two_ne i he.symm

theorem red_iff_adjacent {z a b : Plane} {s t : ℝ}
    (G : Geometry A D s t z a b) {i j : Fin R.n} (hne : i≠j) :
    dist (R.v i) (R.v j)=D ↔ R.next i=j ∨ R.next j=i := by
  simpa only [R.next_apply] using
    odd_red_ring_red_iff_neighbor A D (fun _ hp _ hq => G.pair_dist_le_diameter hp hq)
      R.odd R.v R.distinct R.member R.red i j hne

theorem v_red_incident (i : Fin R.n) : R.v i∈redIncident A D :=
  ring_vertex_red_incident R.v R.member R.red i

end RedRing
end BlueP132V1Assembly
namespace BlueP132V1Assembly
open scoped Classical

theorem RedRing.prev_two_ne {A : Finset Plane} {D : ℝ}
    (R : RedRing A D) (i : Fin R.n) : R.next.symm (R.next.symm i) ≠ i := by
  intro h
  have he := congrArg (fun k => R.next (R.next k)) h
  simp only [R.next.apply_symm_apply] at he
  exact R.next_two_ne i he.symm

theorem Geometry.ring_double_has_center
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D) (hp : p ∈ A \ redIncident A D)
    {i j : Fin R.n} (hij : i ≠ j) (hpi : dist p (R.v i) = s)
    (hpj : dist p (R.v j) = s) :
    ∃ k : Fin R.n, (R.next.symm k = i ∧ R.next k = j) ∨
      (R.next.symm k = j ∧ R.next k = i) := by
  classical
  obtain ⟨pA,hpH⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨d,hd0,hdj⟩ := ringRotate_exists_nonzero i j hij
  have hn : 0 < R.n := by have h := R.large; omega
  let w (k : Fin R.n) := R.v (ringRotate i k)
  have hwI : Function.Injective w := R.distinct.comp (ringRotate_injective i)
  have hwA (k : Fin R.n) : w k ∈ A := R.member _
  have hwR (k : Fin R.n) : dist (w k) (w (fnext k)) = D := by
    dsimp only [w]
    rw [ringRotate_keeps_fnext]
    exact R.red _
  have hwOut (k : Fin R.n) : p ≠ w k := by
    intro he
    exact hpH (he ▸ R.v_red_incident (ringRotate i k))
  have hwNR (k : Fin R.n) : dist p (w k) ≠ D := by
    intro hr
    exact hpH (Finset.mem_filter.mpr ⟨pA,w k,hwA k,hr⟩)
  have h0 : ringPoint hn w 0 = R.v i := by
    unfold ringPoint
    dsimp only [w]
    rw [ringRotate_zero i _ (Nat.zero_mod R.n)]
  have hd : ringPoint hn w d.val = R.v j := by
    unfold ringPoint
    dsimp only [w]
    have he : (⟨d.val%R.n,Nat.mod_lt _ hn⟩ : Fin R.n)=d :=
      Fin.ext (Nat.mod_eq_of_lt d.isLt)
    rw [he,hdj]
  have hstep := G.ring_exterior_double_type_two R.large R.odd hwI hwA hwR pA hwOut hwNR
    d.val hd0 d.isLt (by rw [h0]; exact hpi) (by rw [hd]; exact hpj)
  have hh := short_even_two_gives_center (by have h := R.large; omega : 1<R.n) i d hd0 hstep
  simpa only [← hdj,RedRing.next] using hh

theorem Geometry.isolated_blue_to_core_is_on_ring
    {A : Finset Plane} {D s t : ℝ} {z a b p w : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D)
    (hp : p ∈ A \ redIncident A D) (hw : w ∈ redIncident A D) (hblue : dist p w = s) :
    w ∈ R.carrier := by
  classical
  by_contra hn
  have hout (i : Fin R.n) : w ≠ R.v i := by
    intro he
    exact hn (he ▸ R.v_mem i)
  have hOut (i : Fin R.n) : p ≠ R.v i := by
    intro he
    exact (Finset.mem_sdiff.mp hp).2 (he ▸ R.v_red_incident i)
  obtain ⟨i,hwc,_,_⟩ := G.odd_ring_exterior_is_pendant R.large R.odd R.v R.distinct
    R.member R.red hw hout
  let l := R.next.symm i
  let r := R.next i
  let ll := R.next.symm l
  let rr := R.next r
  have hL : R.v l ∈ redShell A D (R.v i) :=
    Finset.mem_filter.mpr ⟨R.member l,R.prev_red i⟩
  have hR : R.v r ∈ redShell A D (R.v i) :=
    Finset.mem_filter.mpr ⟨R.member r,(dist_comm (R.v r) (R.v i)).trans (R.next_red i)⟩
  have hW : w ∈ redShell A D (R.v i) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hwc⟩
  have hll : R.v ll ≠ R.v i := fun he => R.prev_two_ne i (R.distinct he)
  have hrr : R.v rr ≠ R.v i := fun he => R.next_two_ne i (R.distinct he)
  have hlr : R.v l ≠ R.v r := fun he => R.prev_next_ne i (R.distinct he)
  have hpl (j : Fin R.n) : dist p (R.v j) ≤ s := by
    have hn : dist p (R.v j) ≠ D := by
      intro hr
      exact (Finset.mem_sdiff.mp hp).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,R.v j,R.member j,hr⟩)
    exact G.non_diameter_dist_le_blue (Finset.mem_sdiff.mp hp).1 (R.member j) (hOut j) hn
  exact (G.blue_cannot_reach_nonring_pendant hL hR hW hlr
    (R.member ll) (R.member rr) hll hrr (R.prev_red l)
    ((dist_comm (R.v rr) (R.v r)).trans (R.next_red r)) (hout l) (hout r) (hOut i) (hpl l) (hpl r)) hblue

theorem Geometry.isolated_blue_core_neighbors_eq_ring_neighbors
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D) (hp : p ∈ A \ redIncident A D) :
    neighborsAt (redIncident A D) s p = neighborsAt R.carrier s p := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hblue⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨G.isolated_blue_to_core_is_on_ring R hp hw hblue,hblue⟩
  · intro hw
    obtain ⟨hw,hblue⟩ := Finset.mem_filter.mp hw
    obtain ⟨i,rfl⟩ := R.mem_as_v hw
    exact Finset.mem_filter.mpr ⟨R.v_red_incident i,hblue⟩

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.ring_double_has_center
#print axioms BlueP132V1Assembly.Geometry.isolated_blue_core_neighbors_eq_ring_neighbors
namespace BlueP132V1Assembly
open scoped Classical

noncomputable def ringActive {A : Finset Plane} {D : ℝ} (R : RedRing A D) (s : ℝ) :
    Finset (Fin R.n) :=
  Finset.univ.filter (fun i => ∃ p ∈ A \ redIncident A D,
    dist p (R.v (R.next.symm i))=s ∧ dist p (R.v (R.next i))=s)

theorem Geometry.odd_ring_h_core_degree_le_two
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D) (hp : p ∈ A \ redIncident A D) :
    (neighborsAt (redIncident A D) s p).card≤2 := by
  rw [G.isolated_blue_core_neighbors_eq_ring_neighbors R hp]
  have hpA := (Finset.mem_sdiff.mp hp).1
  apply G.odd_ring_blue_card_le_two R.carrier_subset hpA
  · intro u hu h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpA,u,R.carrier_subset hu,h⟩)
  · intro x hx y hy hxy hpx hpy
    obtain ⟨i,rfl⟩ := R.mem_as_v hx
    obtain ⟨j,rfl⟩ := R.mem_as_v hy
    have hne : i≠j := fun h => hxy (congrArg R.v h)
    obtain ⟨c,hc⟩ := G.ring_double_has_center R hp hne hpx hpy
    have hprev : dist (R.v c) (R.v (R.next.symm c))=D :=
      (dist_comm (R.v c) (R.v (R.next.symm c))).trans (R.prev_red c)
    have hnext := R.next_red c
    have hredOnly (w : Plane) (hw : w∈R.carrier) (hd : dist (R.v c) w=D) :
        w=R.v (R.next.symm c) ∨ w=R.v (R.next c) := by
      obtain ⟨k,rfl⟩ := R.mem_as_v hw
      have hne : c≠k := by
        intro h
        rw [h,dist_self] at hd
        exact (positive_radius G.diam_mem).ne' hd.symm
      rcases (R.red_iff_adjacent G hne).mp hd with he | he
      · exact Or.inr (congrArg R.v he.symm)
      · exact Or.inl (congrArg R.v (R.next.injective (he.trans (R.next.apply_symm_apply c).symm)))
    rcases hc with ⟨hli,hrj⟩ | ⟨hlj,hri⟩
    · refine ⟨R.v c,R.v_mem c,?_,?_,?_⟩
      · simpa only [hli] using hprev
      · simpa only [hrj] using hnext
      · intro w hw' hd
        simpa only [hli,hrj] using hredOnly w hw' hd
    · refine ⟨R.v c,R.v_mem c,?_,?_,?_⟩
      · simpa only [hri] using hnext
      · simpa only [hlj] using hprev
      · intro w hw' hd
        exact (by simpa only [hlj,hri] using hredOnly w hw' hd :
          w=R.v j ∨ w=R.v i).elim Or.inr Or.inl

theorem Geometry.odd_ring_h_double_center
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D)
    (hp : p ∈ A \ redIncident A D) (hdeg : (neighborsAt (redIncident A D) s p).card=2) :
    ∃ j ∈ ringActive R s, R.v (R.next.symm j)≠R.v (R.next j) ∧
      R.v (R.next.symm j) ∈ neighborsAt (redIncident A D) s p ∧
      R.v (R.next j) ∈ neighborsAt (redIncident A D) s p := by
  let B := neighborsAt (redIncident A D) s p
  have hp2 : 1 < B.card := by change 1 < (neighborsAt (redIncident A D) s p).card; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hp2
  obtain ⟨hx',hpx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy',hpy⟩ := Finset.mem_filter.mp hy
  obtain ⟨i,rfl⟩ := R.mem_as_v (G.isolated_blue_to_core_is_on_ring R hp hx' hpx)
  obtain ⟨j,rfl⟩ := R.mem_as_v (G.isolated_blue_to_core_is_on_ring R hp hy' hpy)
  have hne : i≠j := fun h => hxy (congrArg R.v h)
  obtain ⟨c,hc⟩ := G.ring_double_has_center R hp hne hpx hpy
  have hblu : dist p (R.v (R.next.symm c))=s ∧ dist p (R.v (R.next c))=s := by
    rcases hc with ⟨hli,hrj⟩ | ⟨hlj,hri⟩
    · simpa only [hli,hrj] using And.intro hpx hpy
    · simpa only [hlj,hri] using And.intro hpy hpx
  refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hblu⟩,?_,?_,?_⟩
  · exact fun h => R.prev_next_ne c (R.distinct h)
  · exact Finset.mem_filter.mpr ⟨R.v_red_incident _,hblu.1⟩
  · exact Finset.mem_filter.mpr ⟨R.v_red_incident _,hblu.2⟩

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.odd_ring_h_core_degree_le_two
#print axioms BlueP132V1Assembly.Geometry.odd_ring_h_double_center
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (Opposite)

/-- At an active red-ring center c, a proposed blue edge c--r is impossible
    when r is on the side opposite one ring neighbor across the other red
    edge. This exposes the only geometric fact required for the blocked
    interface and pendant charge, without tying it to any indexing. -/
theorem Geometry.active_center_opposite_forbids_blue
    {A : Finset Plane} {D s t : ℝ} {z a b r : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D) (i : Fin R.n)
    (hi : i ∈ ringActive R s) (hr : r∈A) (hir : dist r (R.v i)=s)
    (hop : Opposite (R.v i) (R.v (R.next.symm i)) (R.v (R.next i)) r ∨
      Opposite (R.v i) (R.v (R.next i)) (R.v (R.next.symm i)) r) :
    False := by
  obtain ⟨_,p,hp,hprev,hnext⟩ := Finset.mem_filter.mp hi
  have hpA := (Finset.mem_sdiff.mp hp).1
  have hprevA := R.member (R.next.symm i)
  have hnextA := R.member (R.next i)
  have hcentA := R.member i
  have hprec : dist (R.v (R.next.symm i)) (R.v i)=D := R.prev_red i
  have hnextc : dist (R.v (R.next i)) (R.v i)=D :=
    (dist_comm (R.v (R.next i)) (R.v i)).trans (R.next_red i)
  have hdiff : R.v (R.next.symm i)≠R.v (R.next i) := fun h => R.prev_next_ne i (R.distinct h)
  have hnonR (y : Plane) (hy : y∈A) : dist p y≠D := by
    intro h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpA,y,hy,h⟩)
  have hpc : dist p (R.v i)≤s := by
    by_cases h : p = R.v i
    · rw [h,dist_self]
      exact (positive_radius G.blue_mem).le
    · exact G.non_diameter_dist_le_blue hpA hcentA h (hnonR _ hcentA)
  have hpr : dist p r = s := by
    rcases hop with hh | hh
    · exact G.type2_other_side_forces_blue hpA hr
        ((dist_comm (R.v i) (R.v (R.next.symm i))).trans hprec) hnextc
        (Ne.symm hdiff) hprev hnext hir hh (hnonR r hr)
    · exact G.type2_other_side_forces_blue hpA hr
        (R.next_red i) hprec hdiff hnext hprev hir hh (hnonR r hr)
  have hrd := G.common_red_parent_forces_third_diameter hcentA hprevA hnextA hr hdiff
    hpc hprev hnext hpr ((dist_comm _ _).trans hprec) (R.next_red i)
  rw [dist_comm] at hrd
  exact (ne_of_lt G.blue_lt) (hir.symm.trans hrd)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.active_center_opposite_forbids_blue
/- P132 internal blue pairs occur at cyclic interfaces.
   This module uses actual, previously verified ring--ring/ring--pendant/
   pendant--pendant blue step theorems. Append after RedRing and
   ring successor tools. New Lean adapter draft, not locally compiled. -/
namespace BlueP132V1Assembly
open scoped Classical

namespace RedRing

variable {A : Finset Plane} {D : ℝ} (R : RedRing A D)

noncomputable def pendantAt (i : Fin R.n) : Finset Plane :=
  (redIncident A D \ R.carrier).filter (fun p => dist (R.v i) p=D)

noncomputable def leftGroup (i : Fin R.n) : Finset Plane :=
  insert (R.v (R.next.symm i)) (R.pendantAt i)

noncomputable def rightGroup (i : Fin R.n) : Finset Plane :=
  insert (R.v (R.next (R.next i))) (R.pendantAt (R.next i))

theorem prev_mem_leftGroup (i : Fin R.n) :
    R.v (R.next.symm i)∈R.leftGroup i := by simp [leftGroup]

theorem next_two_mem_rightGroup (i : Fin R.n) :
    R.v (R.next (R.next i))∈R.rightGroup i := by simp [rightGroup]

theorem pendant_mem_leftGroup {i : Fin R.n} {p : Plane} (hp : p∈R.pendantAt i) :
    p∈R.leftGroup i := Finset.mem_insert.mpr (Or.inr hp)

theorem pendant_mem_rightGroup {i : Fin R.n} {p : Plane} (hp : p∈R.pendantAt (R.next i)) :
    p∈R.rightGroup i := Finset.mem_insert.mpr (Or.inr hp)

theorem pendant_off_ring {i : Fin R.n} {p : Plane} (hp : p∈R.pendantAt i) :
    ∀ k : Fin R.n, p≠R.v k := by
  have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
  intro k he
  exact h (by rw [he]; exact R.v_mem k)

theorem pendant_parent_red {i : Fin R.n} {p : Plane} (hp : p∈R.pendantAt i) :
    dist (R.v i) p=D := (Finset.mem_filter.mp hp).2

/-- Adapter factoring the finite-red-incidence descriptor from the
    geometric short-step proof. The two inputs have their own public
    interface in the complete ring assembly; no short-step is assumed. -/
theorem internal_blue_in_interface_of_parents
    {s t : ℝ} {z a b p q : Plane}
    (G : Geometry A D s t z a b)
    (incident_mem : ∀ x∈redIncident A D,x∈A)
    (has_parent : ∀ x∈redIncident A D \ R.carrier,∃ i : Fin R.n,x∈R.pendantAt i)
    (hp : p∈redIncident A D) (hq : q∈redIncident A D) (hBlue : dist p q=s) :
    ∃ i : Fin R.n,
      (p∈R.leftGroup i ∧ q∈R.rightGroup i) ∨
      (q∈R.leftGroup i ∧ p∈R.rightGroup i) := by
  have hn1 : 1<R.n := by have hn := R.large; omega
  have ht : 0≤t := by rw [←G.za]; exact dist_nonneg
  have hs : 0<s := ht.trans_lt G.third_lt
  let goal (u v : Plane) : Prop := ∃ c : Fin R.n,
    (u∈R.leftGroup c ∧ v∈R.rightGroup c) ∨
    (v∈R.leftGroup c ∧ u∈R.rightGroup c)
  have swapGoal (u v : Plane) (h : goal u v) : goal v u := by
    obtain ⟨c,h⟩ := h
    exact ⟨c,h.elim Or.inr Or.inl⟩
  have short_pendant {i j : Fin R.n} {u : Plane}
      (hu : u∈R.pendantAt i) (hji : j≠i) : dist u (R.v j)≤s := by
    have huInc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have huA := incident_mem u huInc
    have hjA := R.member j
    have huj := R.pendant_off_ring hu j
    have hd : dist u (R.v j)∈radii A := by
      unfold radii
      exact Finset.mem_image.mpr ⟨(u,R.v j),Finset.mem_offDiag.mpr ⟨huA,hjA,huj⟩,rfl⟩
    apply G.blue_max _ hd
    apply lt_of_le_of_ne (G.pair_dist_le_diameter huA hjA)
    intro redj
    have redi : dist u (R.v i)=D := (dist_comm _ _).trans (R.pendant_parent_red hu)
    exact hji (exterior_has_at_most_one_red_ring_neighbor A D
      (fun _ hU _ hV => G.pair_dist_le_diameter hU hV)
      R.odd R.v R.distinct R.member R.red u huA (R.pendant_off_ring hu)
      j i redj redi)
  have mixed (i j : Fin R.n) (u : Plane) (hu : u∈R.pendantAt j)
      (hB : dist (R.v i) u=s) : goal (R.v i) u := by
    have hne : i≠j := by
      intro he
      rw [he] at hB
      exact (ne_of_lt G.blue_lt) (hB.symm.trans (R.pendant_parent_red hu))
    obtain ⟨d,hd0,hdj⟩ := ringRotate_exists_nonzero i j hne
    have huInc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have redP : dist u (R.v (ringRotate i d))=D := by
      rw [hdj,dist_comm]
      exact R.pendant_parent_red hu
    have hStep := G.ring_pendant_blue_short_step_from R.large R.odd R.distinct R.member R.red
      (incident_mem u huInc) (R.pendant_off_ring hu) i d redP hB
    obtain ⟨c,hc⟩ := short_even_two_gives_center hn1 i d hd0 hStep
    change ((R.next.symm c=i ∧ R.next c=ringRotate i d) ∨
      (R.next.symm c=ringRotate i d ∧ R.next c=i)) at hc
    rw [hdj] at hc
    rcases hc with ⟨hprev,hnext⟩ | ⟨hprev,hnext⟩
    · refine ⟨c,Or.inl ⟨?_,R.pendant_mem_rightGroup ?_⟩⟩
      · rw [←hprev]
        exact R.prev_mem_leftGroup c
      · rwa [hnext]
    · have hn_j : R.next j=c := by rw [←hprev,R.next.apply_symm_apply]
      refine ⟨j,Or.inr ⟨R.pendant_mem_leftGroup hu,?_⟩⟩
      have hnn : R.next (R.next j)=i := by rw [hn_j,hnext]
      rw [←hnn]
      exact R.next_two_mem_rightGroup j

  by_cases hpRing : p∈R.carrier
  · obtain ⟨i,rfl⟩ := R.mem_as_v hpRing
    by_cases hqRing : q∈R.carrier
    · obtain ⟨j,rfl⟩ := R.mem_as_v hqRing
      have hij : i≠j := by
        intro he
        rw [he,dist_self] at hBlue
        exact (ne_of_gt hs) hBlue.symm
      obtain ⟨d,hd0,hdj⟩ := ringRotate_exists_nonzero i j hij
      have hB : dist (R.v i) (R.v (ringRotate i d))=s := by rwa [hdj]
      have hStep := G.ring_ring_blue_step_from R.large R.odd R.distinct R.member R.red i d hd0 hB
      obtain ⟨c,hc⟩ := short_step_three_gives_interface hn1 i d hd0 hStep
      change ((R.next.symm c=i ∧ R.next (R.next c)=ringRotate i d) ∨
        (R.next.symm c=ringRotate i d ∧ R.next (R.next c)=i)) at hc
      rw [hdj] at hc
      have hLeft := R.prev_mem_leftGroup c
      have hRight := R.next_two_mem_rightGroup c
      rcases hc with ⟨hprev,hnext⟩ | ⟨hprev,hnext⟩
      · exact ⟨c,Or.inl ⟨by simpa only [hprev] using hLeft,by simpa only [hnext] using hRight⟩⟩
      · exact ⟨c,Or.inr ⟨by simpa only [hprev] using hLeft,by simpa only [hnext] using hRight⟩⟩
    · obtain ⟨j,hj⟩ := has_parent q (Finset.mem_sdiff.mpr ⟨hq,hqRing⟩)
      exact mixed i j q hj hBlue
  · obtain ⟨i,hi⟩ := has_parent p (Finset.mem_sdiff.mpr ⟨hp,hpRing⟩)
    by_cases hqRing : q∈R.carrier
    · obtain ⟨j,rfl⟩ := R.mem_as_v hqRing
      exact swapGoal (R.v j) p (mixed j i p hi ((dist_comm _ _).trans hBlue))
    · obtain ⟨j,hj⟩ := has_parent q (Finset.mem_sdiff.mpr ⟨hq,hqRing⟩)
      have hStep := G.pendants_blue_parent_neighbor R.large R.odd R.distinct R.member R.red i j
        (incident_mem p hp) (incident_mem q hq)
        (R.pendant_off_ring hi) (R.pendant_off_ring hj)
        (R.pendant_parent_red hi) (R.pendant_parent_red hj)
        (fun _ hk => short_pendant hi hk) (fun _ hk => short_pendant hj hk) hBlue
      rcases hStep with hNext | hNext
      · have he : R.next i=j := (R.next_apply i).trans hNext
        exact ⟨i,Or.inl ⟨R.pendant_mem_leftGroup hi,R.pendant_mem_rightGroup (by rwa [he])⟩⟩
      · have he : R.next j=i := (R.next_apply j).trans hNext
        exact ⟨j,Or.inr ⟨R.pendant_mem_leftGroup hj,R.pendant_mem_rightGroup (by rwa [he])⟩⟩

theorem pendantAt_of_off_carrier
    {s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    (hp : p∈redIncident A D \ R.carrier) : ∃ i : Fin R.n,p∈R.pendantAt i := by
  obtain ⟨hpInc,hnot⟩ := Finset.mem_sdiff.mp hp
  have hout (i : Fin R.n) : p≠R.v i := by
    intro he
    exact hnot (by rw [he]; exact R.v_mem i)
  obtain ⟨i,hi,_,_⟩ := G.odd_ring_exterior_is_pendant R.large R.odd
    R.v R.distinct R.member R.red hpInc hout
  exact ⟨i,Finset.mem_filter.mpr ⟨hp,(dist_comm _ _).trans hi⟩⟩

/-- All blue edges within the actual red-incident core cross some ring
    interface, in one of the two endpoint orientations. -/
theorem internal_blue_in_interface
    {s t : ℝ} {z a b p q : Plane} (G : Geometry A D s t z a b)
    (hp : p∈redIncident A D) (hq : q∈redIncident A D) (hBlue : dist p q=s) :
    ∃ i : Fin R.n,
      (p∈R.leftGroup i ∧ q∈R.rightGroup i) ∨
      (q∈R.leftGroup i ∧ p∈R.rightGroup i) :=
  R.internal_blue_in_interface_of_parents G
    (fun _ hm => (Finset.mem_filter.mp hm).1)
    (fun _ hm => R.pendantAt_of_off_carrier G hm) hp hq hBlue

theorem pendantAt_unique {s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    {i j : Fin R.n} (hp : p∈R.pendantAt i) (hq : p∈R.pendantAt j) : i=j := by
  have hmem : p∈A := (Finset.mem_filter.mp
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
  exact exterior_has_at_most_one_red_ring_neighbor A D
    (fun _ hU _ hV => G.pair_dist_le_diameter hU hV)
    R.odd R.v R.distinct R.member R.red p hmem (R.pendant_off_ring hp) i j
    ((dist_comm _ _).trans (R.pendant_parent_red hp))
    ((dist_comm _ _).trans (R.pendant_parent_red hq))

end RedRing
end BlueP132V1Assembly
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132RingCharges (available blocked)

namespace RedRing
variable {A : Finset Plane} {D : ℝ} (R : RedRing A D)

noncomputable def occupied : Finset (Fin R.n) :=
  Finset.univ.filter (fun i => (R.pendantAt i).Nonempty)

noncomputable def pendantInterfaces (s : ℝ) : Finset (Fin R.n) :=
  Finset.univ.filter (fun i =>
    ∃ p ∈ R.leftGroup i, ∃ q ∈ R.rightGroup i, dist p q=s ∧
      (p∈R.pendantAt i ∨ q∈R.pendantAt (R.next i)))

def occupies (p : Pairs) (i : Fin R.n) : Prop :=
  (p.1∈R.leftGroup i ∧ p.2∈R.rightGroup i) ∨
  (p.2∈R.leftGroup i ∧ p.1∈R.rightGroup i)

theorem occupied_card_le_off_carrier {s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) : R.occupied.card ≤ (redIncident A D \ R.carrier).card := by
  classical
  let f (i : Fin R.n) : Plane := if h : i∈R.occupied then
    Classical.choose (Finset.mem_filter.mp h).2 else 0
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    change i∈R.occupied at hi
    have hh := Classical.choose_spec (Finset.mem_filter.mp hi).2
    change f i ∈ redIncident A D \ R.carrier
    simpa only [f,dite_eq_left hi] using (Finset.mem_filter.mp hh).1
  · intro i hi j hj he
    change i∈R.occupied at hi
    change j∈R.occupied at hj
    have hh := Classical.choose_spec (Finset.mem_filter.mp hi).2
    have hh' := Classical.choose_spec (Finset.mem_filter.mp hj).2
    have he' : Classical.choose (Finset.mem_filter.mp hi).2 =
        Classical.choose (Finset.mem_filter.mp hj).2 := by
      simpa only [f,dite_eq_left hi,dite_eq_left hj] using he
    rw [← he'] at hh'
    exact R.pendantAt_unique G hh hh'

theorem ring_card_add_occupied_le_core {s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) :
    Fintype.card (Fin R.n)+R.occupied.card ≤ (redIncident A D).card := by
  have hRing : R.carrier ⊆ redIncident A D := by
    intro p hp
    obtain ⟨i,rfl⟩ := R.mem_as_v hp
    exact R.v_red_incident i
  have he : R.carrier ∪ (redIncident A D \ R.carrier) = redIncident A D :=
    Finset.union_sdiff_of_subset hRing
  have hDis : Disjoint R.carrier (redIncident A D \ R.carrier) := Finset.disjoint_sdiff
  have hc : (redIncident A D).card = R.n+(redIncident A D \ R.carrier).card := by
    calc
      _ = (R.carrier ∪ (redIncident A D \ R.carrier)).card := congrArg Finset.card he.symm
      _ = _ := by rw [Finset.card_union_of_disjoint hDis,R.carrier_card]
  rw [Fintype.card_fin,hc]
  exact Nat.add_le_add_left (R.occupied_card_le_off_carrier G) _

end RedRing

theorem Geometry.odd_ring_count_given_local_interfaces
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (R : RedRing A D)
    (hUpper : ∀ i : Fin R.n, ∀ u ∈ R.leftGroup i, ∀ v ∈ R.rightGroup i,
      ∀ u' ∈ R.leftGroup i, ∀ v' ∈ R.rightGroup i,
        dist u v=s → dist u' v'=s → u=u' ∧ v=v')
    (hBare : ∀ i : Fin R.n, R.next.symm i ∈ ringActive R s ∨
      R.next (R.next i) ∈ ringActive R s →
      dist (R.v (R.next.symm i)) (R.v (R.next (R.next i))) ≠ s)
    (hRight : ∀ i : Fin R.n, ∀ p∈R.pendantAt i,
      dist p (R.v (R.next (R.next i)))=s → R.next (R.next i)∉ringActive R s) :
    (blueUp A s).card≤A.card := by
  classical
  apply le_of_lt
  apply G.odd_ring_budget_from_ledger R.carries_as_odd R.next (ringActive R s) R.occupied
    (R.pendantInterfaces s) (fun i => R.v (R.next.symm i)) (fun i => R.v (R.next i)) R.occupies
  · intro i hi
    obtain ⟨_,p,hp,q,hq,hBlue,hpend⟩ := Finset.mem_filter.mp hi
    exact hpend.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,h⟩)
  · intro i hi _ hn
    obtain ⟨_,p,hp,q,hq,hBlue,hpend⟩ := Finset.mem_filter.mp hi
    have hno : q∉R.pendantAt (R.next i) :=
      fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,h⟩)
    have hp' := hpend.resolve_right hno
    have he := (Finset.mem_insert.mp hq).resolve_right hno
    rw [he] at hBlue
    exact hRight i p hp' hBlue
  · exact R.ring_card_add_occupied_le_core G
  · intro p hp
    obtain ⟨hup,hT⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB,_⟩ := Finset.mem_filter.mp hup
    have hBlue := (mem_allBlue.mp hB).2.2.2
    obtain ⟨i,hi⟩ := R.internal_blue_in_interface G hT.1 hT.2 hBlue
    have haveSlot (x y : Plane) (hx : x∈R.leftGroup i) (hy : y∈R.rightGroup i)
        (hxy : dist x y=s) : i∈available R.next (ringActive R s) (R.pendantInterfaces s) := by
      apply Finset.mem_union.mpr
      rcases Finset.mem_insert.mp hx with h|h
      · rcases Finset.mem_insert.mp hy with h'|h'
        · refine Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩)
          intro hi
          rw [h,h'] at hxy
          exact (hBare i ((Finset.mem_filter.mp hi).2)) hxy
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,y,hy,hxy,Or.inr h'⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,y,hy,hxy,Or.inl h⟩)
    rcases hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨i,haveSlot p.1 p.2 h₁ h₂ hBlue,Or.inl ⟨h₁,h₂⟩⟩
    · exact ⟨i,haveSlot p.2 p.1 h₁ h₂ ((dist_comm _ _).trans hBlue),Or.inr ⟨h₁,h₂⟩⟩
  · intro p hp q hq i hpi hqi
    obtain ⟨hBp,hP⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hBq,hQ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    have hpBlue := (mem_allBlue.mp hBp).2.2.2
    have hqBlue := (mem_allBlue.mp hBq).2.2.2
    have hSwap (h₁ : p.1=q.2) (h₂ : p.2=q.1) : False := by
      rw [h₁,h₂] at hP
      exact ((not_lt_of_ge hQ.le) hP)
    rcases hpi with ⟨hp₁,hp₂⟩ | ⟨hp₁,hp₂⟩ <;>
      rcases hqi with ⟨hq₁,hq₂⟩ | ⟨hq₁,hq₂⟩
    · obtain ⟨h₁,h₂⟩ := hUpper i p.1 hp₁ p.2 hp₂ q.1 hq₁ q.2 hq₂ hpBlue hqBlue
      exact Prod.ext h₁ h₂
    · obtain ⟨h₁,h₂⟩ := hUpper i p.1 hp₁ p.2 hp₂ q.2 hq₁ q.1 hq₂ hpBlue ((dist_comm _ _).trans hqBlue)
      exact (hSwap h₁ h₂).elim
    · obtain ⟨h₁,h₂⟩ := hUpper i p.2 hp₁ p.1 hp₂ q.1 hq₁ q.2 hq₂ ((dist_comm _ _).trans hpBlue) hqBlue
      exact (hSwap h₂ h₁).elim
    · obtain ⟨h₁,h₂⟩ := hUpper i p.2 hp₁ p.1 hp₂ q.2 hq₁ q.1 hq₂
        ((dist_comm _ _).trans hpBlue) ((dist_comm _ _).trans hqBlue)
      exact Prod.ext h₂ h₁
  · intro q hq
    exact G.odd_ring_h_core_degree_le_two R hq
  · intro q hq hn
    exact G.odd_ring_h_double_center R hq hn

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.odd_ring_count_given_local_interfaces

#print axioms BlueP132V1Assembly.Geometry.ring_exterior_double_type_two

namespace BlueP132BFrame

theorem positive_quadrant_dot_ge_left
    {S x y X Y : ℝ} (hS : 0 < S) (hx : 0 < x) (hX : 0 < X)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (hord : x ≤ X)
    (ha : x^2+y^2=S^2) (hb : X^2+Y^2=S^2) :
    S*x ≤ x*X+y*Y := by
  have hXS : X ≤ S := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (by linarith only [hS,hX] : 0 < X+S)
    nlinarith only [hm,hb,sq_nonneg Y]
  have hYy : Y ≤ y := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (by linarith only [h,hy] : 0 < Y+y)
    have hn := mul_nonneg (sub_nonneg.mpr hord) (by linarith only [hX,hx] : 0 ≤ X+x)
    nlinarith only [hm,hn,ha,hb]
  have h₁ := mul_nonneg (sub_nonneg.mpr hYy) hY
  have h₂ := mul_nonneg (sub_nonneg.mpr (hord.trans hXS)) (sub_nonneg.mpr hXS)
  have h₃ := mul_nonneg hX.le (sub_nonneg.mpr hXS)
  nlinarith only [hb,h₁,h₂,h₃]

theorem saturated_leaf_contact_is_cap
    {D s X Y U V : ℝ} (hD : 0 < D) (hs : 0 < s) (hsD : s < D) (hw : D^2 < 2*s^2)
    (hQ : X^2+Y^2=s^2) (hQB : Sq X Y D 0 < s^2)
    (hU : U^2+V^2=D^2) (hV : 0 < V) (hUB : Sq U V D 0 = s^2)
    (hc : Sq X Y U V=s^2) : Y < 0 := by
  by_contra! hY
  have hX : D/2 < X := by
    unfold Sq at hQB
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr h)
    nlinarith only [hQ,hQB,hm]
  have hUeq : 2*D*U=2*D^2-s^2 := by unfold Sq at hUB; nlinarith only [hU,hUB]
  have hh := mul_pos hs (sub_pos.mpr hsD)
  have hprod := mul_pos (sub_pos.mpr hsD)
    (by nlinarith only [hw,hh] : 0 < s^2+D*s-D^2)
  have hscale : D/2 < (s/D)*U := by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hD).2
    by_contra! hle
    have hh := mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr hle)
    nlinarith only [hprod,congrArg (fun y : ℝ => s*y) hUeq,hh]
  let A := (s/D)*U
  let B := (s/D)*V
  have hA : 0 < A := by dsimp only [A]; linarith only [hD,hscale]
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hs.le hD.le) hV.le
  have hAB : A^2+B^2=s^2 := by
    dsimp only [A,B]
    field_simp [hD.ne']
    linear_combination hU
  have hDot : X*U+Y*V=D^2/2 := by
    unfold Sq at hc
    nlinarith only [hQ,hU,hc]
  have hScaled : X*A+Y*B=s*D/2 := by
    dsimp only [A,B]
    field_simp [hD.ne']
    linear_combination 2*hDot
  have hX0 : 0 < X := by linarith only [hD,hX]
  rcases le_total X A with hXA | hAX
  · have hdot := positive_quadrant_dot_ge_left hs hX0 hA hY hB hXA hQ hAB
    have hm := mul_pos hs (sub_pos.mpr hX)
    nlinarith only [hScaled,hdot,hm]
  · have hdot := positive_quadrant_dot_ge_left hs hA hX0 hB hY hAX hAB hQ
    have hm := mul_pos hs (sub_pos.mpr hscale)
    nlinarith only [hScaled,hdot,hm]

end BlueP132BFrame

namespace BlueP132V1Assembly

/-- Once the left blue leaf is saturated, an ordinary point blue to it
    and to a must be in the cap; the cap condition then conflicts with any
    opposite red fan leaf. This discharges the two-fan same-anchor slot. -/
theorem Geometry.saturated_left_anchor_pair_impossible
    {A : Finset Plane} {D s t : ℝ} {z a b q x v : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hq : q ∈ A) (hqa : dist q a = s) (hqb : dist q b < s)
    (hx : x ∈ redFan A D a b) (hxb : dist x b = s)
    (hv : v ∈ redFan A D b a) (hqx : dist q x = s) : False := by
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have ht := positive_radius G.third_mem
  have hm := mul_pos (sub_pos.mpr G.third_lt) (by linarith only [ht,G.third_lt] : 0 < s+t)
  have hwide : D^2 < 2*s^2 := by nlinarith only [hm,G.wide]
  obtain ⟨hxX,hxY,hxSq⟩ := G.redFan_left_coords F hx hxb.le
  obtain ⟨hvX,hvY,hvSq⟩ :=
    G.right_fan_wide_coords F hv (G.right_fan_to_opposite_short hodd hv)
  obtain ⟨hvA,_,_⟩ := Finset.mem_filter.mp hv
  have hvClose := G.right_fan_to_opposite_short hodd hv
  have hqSq : (F.X q)^2+(F.Y q)^2=s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xa,F.Ya,hqa] using F.metric q a
  have hqBSq : BlueP132BFrame.Sq (F.X q) (F.Y q) D 0<s^2 := by
    have hR : 0 < (s-dist q b)*(s+dist q b) :=
      mul_pos (sub_pos.mpr hqb) (by linarith only [hs,(dist_nonneg : 0 ≤ dist q b)])
    have hval : dist q b ^ 2<s^2 := by nlinarith only [hR]
    have hm := F.metric q b
    simpa only [F.Xb,F.Yb] using hm.trans_lt hval
  have hxBSq : BlueP132BFrame.Sq (F.X x) (F.Y x) D 0=s^2 := by
    simpa only [F.Xb,F.Yb,hxb] using F.metric x b
  have hqxSq := (F.metric q x).trans (congrArg (fun k : ℝ => k^2) hqx)
  have hcap := BlueP132BFrame.saturated_leaf_contact_is_cap hD hs G.blue_lt hwide
    hqSq hqBSq hxSq hxY hxBSq hqxSq
  have hred := G.cap_blue_to_a_forces_red_to_right_fan F hq hcap.le hqa hv
  have hxEq : D*(2*F.X x-D)=D^2-s^2 := by
    unfold BlueP132BFrame.Sq at hxBSq
    nlinarith only [hxSq,hxBSq]
  have hxFactor : 0 < 2*F.X x-D := by
    have hh := mul_pos (sub_pos.mpr G.blue_lt) (by linarith only [hs,hD] : 0 < D+s)
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hD.le h
    nlinarith only [hh,h',hxEq]
  have hqX : F.X q<D := by
    by_contra! h
    have h₁ := mul_nonneg (sub_nonneg.mpr h)
      (by linarith only [h,hD] : 0 ≤ F.X q+D)
    have h₂ := mul_pos (sub_pos.mpr G.blue_lt) (by linarith only [hs,hD] : 0 < D+s)
    nlinarith only [hqSq,h₁,h₂,sq_nonneg (F.Y q)]
  let W := BlueP132BFrame.Sq (F.X q) (F.Y q) (D-F.X x) (F.Y x)
  have hw : W = s^2+(2*F.X x-D)*(2*F.X q-D) := by
    dsimp only [W, BlueP132BFrame.Sq]
    unfold BlueP132BFrame.Sq at hqxSq
    linear_combination hqxSq
  have hW : W < D^2 := by
    have h := mul_pos hxFactor (sub_pos.mpr hqX)
    nlinarith only [hxEq,hw,h]
  have hvASq : (F.X v)^2+(F.Y v)^2≤s^2 := by
    simpa [BlueP132BFrame.Sq,F.Xa,F.Ya] using
      (F.metric v a).trans_le (BlueP132BFrame.sq_le_of_dist_le hvClose)
  have hvXle : F.X v ≤ D-F.X x := by
    by_contra! h
    have hm' := mul_pos hD (sub_pos.mpr h)
    nlinarith only [hvASq,hvSq,hxEq,hm']
  have hvYle : F.Y v ≤ F.Y x := by
    by_contra! h
    have hm' := mul_pos (sub_pos.mpr h) (by linarith only [hvY,hxY] : 0 < F.Y v+F.Y x)
    have hN := mul_nonneg
      (show 0 ≤ (D-F.X v)-F.X x by linarith only [hvXle])
      (show 0 ≤ (D-F.X v)+F.X x by linarith only [hvX,hxX,hD])
    nlinarith only [hm',hN,hvSq,hxSq]
  have hvle : dist q v ^ 2 ≤ W := by
    have hdist := F.metric q v
    unfold BlueP132BFrame.Sq at hdist
    dsimp only [W,BlueP132BFrame.Sq]
    have hm₁ := mul_nonneg (sub_nonneg.mpr hqX.le)
      (show 0 ≤ (D-F.X x)-F.X v by linarith only [hvXle])
    have hm₂ := mul_nonneg (neg_nonneg.mpr hcap.le) (sub_nonneg.mpr hvYle)
    nlinarith only [hdist,hvSq,hxSq,hm₁,hm₂]
  rw [hred] at hvle
  exact (not_le_of_gt hW) hvle

end BlueP132V1Assembly

#print axioms BlueP132BFrame.saturated_leaf_contact_is_cap
#print axioms BlueP132V1Assembly.Geometry.saturated_left_anchor_pair_impossible
/- P132 saturated p0 two-fan gate: no triangle functions or sampling.
   Offline Lean draft. Append after Mathlib or existing P132 modules.
   The main inequalities use the exact algebraic squares of the three
   positive roots, and use rational bounds simpler than the paper's. -/
namespace BlueP132P0Gate

-- Unlike a one-sided squared comparison, both numbers below are nonnegative.
private theorem nonneg_lt_from_sq_lt {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2<y^2) :
    x<y := by
  by_contra! hh
  have hm := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hx hy)
  nlinarith only [hm,h]

theorem saturated_root_gap
    {L d r S A : ℝ}
    (hL : 0<L) (hL2 : 1/2<L^2) (hL1 : L<1)
    (hd : d=1-L^2) (hr : 0≤r) (hS : 0≤S) (hA : 0≤A)
    (hr2 : r^2=L^2-1/4) (hS2 : S^2=L^2-d^2/4)
    (hA2 : A^2=L^2-L^4/4) :
    2*L-1<r+S-A ∧ r+S-A<L := by
  have hLsq : L^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr hL1) (show 0<1+L by linarith only [hL])]
  have hd0 : 0<d := by linarith only [hd,hLsq]
  have hd1 : d<1/2 := by linarith only [hd,hL2]
  have hDsq : d^2<1/4 := by
    nlinarith only [mul_pos (sub_pos.mpr hd1) (show 0<1/2+d by linarith only [hd0])]
  have hL4 : L^4<L^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hLsq) (sq_pos_of_pos hL)]
  have hLlow : 2/3<L := by
    by_contra! hh
    nlinarith only [hL2,mul_nonneg (sub_nonneg.mpr hh) (show 0≤2/3+L by linarith only [hL])]
  have hrLow : 7*L/10<r :=
    nonneg_lt_from_sq_lt (by linarith only [hL]) hr (by nlinarith only [hr2,hL2])
  have hALow : 4*L/5<A :=
    nonneg_lt_from_sq_lt (by linarith only [hL]) hA (by nlinarith only [hA2,hL4,hL2])
  have hSLow : L/2<S :=
    nonneg_lt_from_sq_lt (by linarith only [hL]) hS (by nlinarith only [hS2,hDsq,hL2])
  have hRpos : 0<r := by linarith only [hL,hrLow]
  have hApos : 0<A := by linarith only [hL,hALow]
  have hSpos : 0<S := by linarith only [hL,hSLow]
  have hrL : r<L := nonneg_lt_from_sq_lt hr hL.le (by linarith only [hr2])
  have hAL : A<L := nonneg_lt_from_sq_lt hA hL.le
    (by nlinarith only [hA2,pow_pos hL 4])
  have hSL : S<L := nonneg_lt_from_sq_lt hS hL.le
    (by nlinarith only [hS2,sq_pos_of_pos hd0])

  have hDiffA : (A-r)*(A+r)=d*(1+L^2)/4 := by
    linear_combination hA2-hr2-(1+L^2)/4*hd
  have hDiffS : (L-S)*(L+S)=d^2/4 := by linear_combination -hS2
  have hDiffSA : (S-A)*(S+A)=(2*L^2-1)/4 := by
    have hds : d^2=(1-L^2)^2 := congrArg (fun x : ℝ => x^2) hd
    linear_combination hS2-hA2-hds/4
  have hDiffLR : (L-r)*(L+r)=1/4 := by linear_combination -hr2

  -- Lower inequality: split the total deficit into the two deficits
  -- A-r and L-S. Rational comparison bounds them by 3d/8 and d/8.
  have hAden : 3*L/2<A+r := by linarith only [hrLow,hALow]
  have hPoly : 1+L^2<9*L/4 := by
    have hm := mul_pos (sub_pos.mpr hLlow) (sub_pos.mpr hL1)
    nlinarith only [hm,hLlow]
  have hAupper : A-r<3*d/8 := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_right hh (show 0≤A+r by linarith only [hr,hA])
    have h₂ := mul_lt_mul_of_pos_left hAden (show 0<3*d/8 by linarith only [hd0])
    have h₃ := mul_lt_mul_of_pos_left hPoly (show 0<d/4 by linarith only [hd0])
    nlinarith only [h₁,h₂,h₃,hDiffA]
  have hSden : 1<L+S := by linarith only [hSLow,hLlow]
  have hSupper : L-S<d/8 := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_right hh (show 0≤L+S by linarith only [hL,hS])
    have h₂ := mul_lt_mul_of_pos_left hSden (show 0<d/8 by linarith only [hd0])
    have h₃ := mul_pos hd0 (sub_pos.mpr hd1)
    nlinarith only [h₁,h₂,h₃,hDiffS]
  have hhalf : d/2<1-L := by
    nlinarith only [hd,sq_pos_of_pos (sub_pos.mpr hL1)]

  -- Upper inequality: first A-r is bigger than L-S by rationalizing
  -- using A+r<2L, L+S>L and 1+L²>2d.
  have hCore : L-S<A-r := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_right hh (show 0≤A+r by linarith only [hr,hA])
    have h₂ := mul_lt_mul_of_pos_left (show A+r<2*(L+S) by linarith only [hAL,hrL,hSpos])
      (sub_pos.mpr hSL)
    have h₃ := mul_pos hd0 (show 0<1+L^2-2*d by linarith only [hL2,hd1])
    nlinarith only [hDiffA,hDiffS,h₁,h₂,h₃]
  have hUpper : S-A<L-r := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_right hh (show 0≤S+A by linarith only [hS,hA])
    have h₂ := mul_lt_mul_of_pos_left (show L+r<S+A by linarith only [hCore])
      (sub_pos.mpr hrL)
    nlinarith only [hDiffSA,hDiffLR,hLsq,h₁,h₂]
  exact ⟨by linarith only [hAupper,hSupper,hhalf], by linarith only [hUpper]⟩

theorem saturated_sqrt_gap {L : ℝ} (hL : 0<L) (hL2 : 1/2<L^2) (hL1 : L<1) :
    let d := 1-L^2
    let r := Real.sqrt (L^2-1/4)
    let S := Real.sqrt (L^2-d^2/4)
    let A := Real.sqrt (L^2-L^4/4)
    2*L-1<r+S-A ∧ r+S-A<L := by
  dsimp only
  have hLsq : L^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr hL1) (show 0<1+L by linarith only [hL])]
  have hd0 : 0<1-L^2 := sub_pos.mpr hLsq
  have hd1 : 1-L^2<1/2 := by linarith only [hL2]
  have hDsq : (1-L^2)^2<1/4 := by
    nlinarith only [mul_pos (sub_pos.mpr hd1) (show 0<1/2+(1-L^2) by linarith only [hd0])]
  have hL4 : L^4<L^2 := by nlinarith only [mul_pos hd0 (sq_pos_of_pos hL)]
  exact saturated_root_gap hL hL2 hL1 rfl
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by linarith only [hL2]))
    (Real.sq_sqrt (by linarith only [hDsq,hL2]))
    (Real.sq_sqrt (by linarith only [hL4,hL2]))

/-- Equal blue distances to the two saturated fan leaves force their
    midpoint abscissa and the lower of the two possible heights.
    The lower-height choice uses only distance to anchor a≤L. -/
theorem equal_saturated_leaf_coords
    {L d r S A x y : ℝ}
    (hL : 0<L) (hL1 : L<1) (hd : d=1-L^2)
    (hr : 0≤r) (hS : 0≤S) (hA : 0≤A)
    (hr2 : r^2=L^2-1/4) (hS2 : S^2=L^2-d^2/4) (hA2 : A^2=L^2-L^4/4)
    (hpx : (x-(1+d)/2)^2+(y-A)^2=L^2)
    (hpy : (x-(1-d)/2)^2+(y-A)^2=L^2) (ha : x^2+y^2≤L^2) :
    x=1/2 ∧ y=A-S := by
  have hLsq : L^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr hL1) (show 0<1+L by linarith only [hL])]
  have hd0 : 0<d := by linarith only [hd,hLsq]
  have hdx : d*(2*x-1)=0 := by linear_combination hpy-hpx
  have hx : x=1/2 := by
    have hx1 := (mul_eq_zero.mp hdx).resolve_left (ne_of_gt hd0)
    linarith only [hx1]
  have hL4 : L^4<L^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hLsq) (sq_pos_of_pos hL)]
  have hrA : r<A := nonneg_lt_from_sq_lt hr hA (by linarith only [hr2,hA2,hL4,hLsq])
  have hyr : y≤r := by
    rw [hx] at ha
    by_contra! hh
    have h₁ := mul_pos (sub_pos.mpr hh) (show 0<y+r by linarith only [hh,hr])
    nlinarith only [ha,hr2,h₁]
  have hyA : y<A := hyr.trans_lt hrA
  have hsq : (A-y)^2=S^2 := by rw [hx] at hpx; nlinarith only [hpx,hS2]
  have hmul : (A-y-S)*(A-y+S)=0 := by nlinarith only [hsq]
  have hpos : 0<A-y+S := by linarith only [hyA,hS]
  have hy0 := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
  exact ⟨hx,by linarith only [hy0]⟩

/-- Concrete squared-distance forbidden interval, ready for the
    frozen distance trichotomy after scaling back by D. -/
theorem equal_saturated_leaf_sq_gap
    {L d r S A x y τ : ℝ}
    (hL : 0<L) (hL2 : 1/2<L^2) (hL1 : L<1) (hd : d=1-L^2)
    (hr : 0≤r) (hS : 0≤S) (hA : 0≤A)
    (hr2 : r^2=L^2-1/4) (hS2 : S^2=L^2-d^2/4) (hA2 : A^2=L^2-L^4/4)
    (hτ0 : 0≤τ) (hτ : τ<2*L-1)
    (hpx : (x-(1+d)/2)^2+(y-A)^2=L^2)
    (hpy : (x-(1-d)/2)^2+(y-A)^2=L^2) (ha : x^2+y^2≤L^2) :
    τ^2<(x-1/2)^2+(y-r)^2 ∧ (x-1/2)^2+(y-r)^2<L^2 := by
  obtain ⟨hx,hy⟩ := equal_saturated_leaf_coords hL hL1 hd hr hS hA hr2 hS2 hA2 hpx hpy ha
  obtain ⟨hLow,hHigh⟩ := saturated_root_gap hL hL2 hL1 hd hr hS hA hr2 hS2 hA2
  have hm : 0<r+S-A := by linarith only [hτ0,hτ,hLow]
  have h1 := mul_pos (show 0<r+S-A-τ by linarith only [hτ,hLow])
    (show 0<r+S-A+τ by linarith only [hm,hτ0])
  have h2 := mul_pos (sub_pos.mpr hHigh) (show 0<L+(r+S-A) by linarith only [hm,hL])
  rw [hx,hy]
  exact ⟨by nlinarith only [h1],by nlinarith only [h2]⟩

end BlueP132P0Gate

#print axioms BlueP132P0Gate.equal_saturated_leaf_sq_gap


/- P132 sharper same-fan angle. This first section only requires the
   pointwise increment interface below; derivative/library bridge may be
   checked separately. Suggested imports: Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse,
   Mathlib.Tactic.FieldSimp, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring. -/
namespace BlueP132SameFan

def AsinIncrement : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.sqrt 2/2 →
    b-a ≤ Real.arcsin b-Real.arcsin a ∧
      Real.arcsin b-Real.arcsin a ≤ Real.sqrt 2*(b-a)

theorem main_of_increment (hinc : AsinIncrement)
    (hmono : Monotone Real.arcsin) (hHalf : Real.arcsin (1/2:ℝ)=Real.pi/6)
    (d σ : ℝ) (hd : 1<d) (hdR : d≤Real.sqrt 2) (hσ : (d+1)/2<σ) :
    2*Real.arcsin (1/(2*d)) + Real.arcsin (d/2) -
      Real.arcsin (σ/2) + Real.arcsin (d/(2*σ)) < Real.pi/2 := by
  let α : ℝ := 1/(2*d)
  let β : ℝ := d/2
  let γ : ℝ := (d+1)/4
  let η : ℝ := d/(d+1)
  have hd0 : 0<d := by linarith only [hd]
  have hD : 0<d+1 := by linarith only [hd]
  have hR : 0<Real.sqrt 2 := by linarith only [hd,hdR]
  have hR2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hHalfR : (1/2:ℝ)≤Real.sqrt 2/2 := by linarith only [hd,hdR]
  have hα0 : 0≤α := div_nonneg (by norm_num) (mul_pos (by norm_num) hd0).le
  have hαH : α≤(1/2:ℝ) := by
    dsimp only [α]
    exact (div_le_iff₀ (show 0<2*d by linarith only [hd0])).2 (by linarith only [hd])
  have hγ0 : 0≤γ := by dsimp only [γ]; linarith only [hd]
  have hγβ : γ≤β := by dsimp only [γ,β]; linarith only [hd]
  have hβR : β≤Real.sqrt 2/2 := by dsimp only [β]; linarith only [hdR]
  have hηH : (1/2:ℝ)≤η := by
    dsimp only [η]
    exact (le_div_iff₀ hD).2 (by linarith only [hd])
  have hηβ : η≤β := by
    dsimp only [η,β]
    apply (div_le_div_iff₀ hD (by norm_num : (0:ℝ)<2)).2
    nlinarith only [mul_pos hd0 (sub_pos.mpr hd)]
  have hδ : η-(1/2:ℝ)<(d-1)/4 := by
    have hδ' : d/(d+1)<(d-1)/4+1/2 := by
      apply (div_lt_iff₀ hD).2
      nlinarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hd)]
    dsimp only [η]
    linarith only [hδ']
  have hLowEq : 2*((1/2:ℝ)-α)=(d-1)/d := by
    dsimp only [α]
    field_simp [hd0.ne'] <;> ring
  have hLow : (d-1)/d≤2*(Real.arcsin (1/2)-Real.arcsin α) := by
    have h := (hinc α (1/2) hα0 hαH hHalfR).1
    linarith only [h,hLowEq]
  have hUp₁ : Real.arcsin β-Real.arcsin γ ≤ Real.sqrt 2*(d-1)/4 := by
    calc
      Real.arcsin β-Real.arcsin γ ≤ Real.sqrt 2*(β-γ) := (hinc γ β hγ0 hγβ hβR).2
      _ = Real.sqrt 2*(d-1)/4 := by dsimp only [β,γ]; ring
  have hUp₂ : Real.arcsin η-Real.arcsin (1/2) < Real.sqrt 2*(d-1)/4 := by
    calc
      Real.arcsin η-Real.arcsin (1/2) ≤ Real.sqrt 2*(η-1/2) :=
        (hinc (1/2) η (by norm_num) hηH (hηβ.trans hβR)).2
      _ < Real.sqrt 2*((d-1)/4) := mul_lt_mul_of_pos_left hδ hR
      _ = Real.sqrt 2*(d-1)/4 := by ring
  have hRd : Real.sqrt 2*d≤2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hdR hR.le,hR2]
  have hLowFit : Real.sqrt 2*(d-1)/2≤(d-1)/d := by
    apply (le_div_iff₀ hd0).2
    nlinarith only [mul_le_mul_of_nonneg_right hRd (sub_nonneg.mpr hd.le)]
  have hAngle₀ : 2*Real.arcsin α + Real.arcsin β - Real.arcsin γ +
      Real.arcsin η < 3*Real.arcsin (1/2) := by
    linarith only [hLow,hUp₁,hUp₂,hLowFit]
  have hgσ : Real.arcsin γ≤Real.arcsin (σ/2) := by
    apply hmono
    dsimp only [γ]
    linarith only [hσ]
  have hσ0 : 0<2*σ := by linarith only [hd,hσ]
  have hησ : Real.arcsin (d/(2*σ))≤Real.arcsin η := by
    apply hmono
    dsimp only [η]
    exact (div_le_div_iff₀ hσ0 hD).2
      (mul_le_mul_of_nonneg_left (by linarith only [hσ]) hd0.le)
  dsimp only [α,β,γ,η] at hAngle₀ hgσ hησ
  linarith only [hAngle₀,hgσ,hησ,hHalf]

end BlueP132SameFan

#print axioms BlueP132SameFan.main_of_increment

/- Append after same-fan-asin-arithmetic-draft. Suggested imports:
   Mathlib.Analysis.Calculus.MeanValue
   Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
   (Some Mathlib versions put hasDerivAt_arcsin in a separate calculus import.)
   The precisely library-dependent pieces are at the bottom. -/
namespace BlueP132SameFan

/-- The normalized secant formula, with the evaluator specified explicitly. -/
def AsinSlope : Prop :=
  ∀ a b : ℝ, 0≤a → a<b → b≤Real.sqrt 2/2 →
    ∃ c ∈ Set.Ioo a b,
      Real.arcsin b-Real.arcsin a=(b-a)/Real.sqrt (1-c^2)

theorem increment_of_slope (hSlope : AsinSlope) : AsinIncrement := by
  intro a b ha hab hb
  rcases lt_or_eq_of_le hab with hab|rfl
  · obtain ⟨c,hc,hEq⟩ := hSlope a b ha hab hb
    have hc0 : 0≤c := ha.trans hc.1.le
    have hcR : c≤Real.sqrt 2/2 := hc.2.le.trans hb
    have hR0 : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
    have hR2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hc2 : c^2≤1/2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hcR)
        (show 0≤Real.sqrt 2/2+c by linarith only [hc0,hR0])
      nlinarith only [hp,hR2]
    let r := Real.sqrt (1-c^2)
    have hr0 : 0≤r := Real.sqrt_nonneg _
    have hr2 : r^2=1-c^2 := Real.sq_sqrt (by linarith only [hc2])
    have hr : 0<r := by
      by_contra! hn
      have he : r=0 := le_antisymm hn hr0
      rw [he] at hr2
      nlinarith only [hr2,hc2]
    have hr1 : r≤1 := by
      by_contra! hn
      have hh := mul_pos (sub_pos.mpr hn) (show 0<r+1 by linarith only [hr0])
      nlinarith only [hh,hr2,sq_nonneg c]
    have hRr : 1≤Real.sqrt 2*r := by
      have hs2 : 1≤(Real.sqrt 2*r)^2 := by
        rw [mul_pow,hR2,hr2]
        linarith only [hc2]
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn)
        (show 0<1+Real.sqrt 2*r by linarith only [mul_nonneg hR0 hr0])
      nlinarith only [hs2,hp]
    change Real.arcsin b-Real.arcsin a=(b-a)/r at hEq
    rw [hEq]
    constructor
    · apply (le_div_iff₀ hr).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hab.le)
    · apply (div_le_iff₀ hr).2
      have hm := mul_le_mul_of_nonneg_right hRr (sub_nonneg.mpr hab.le)
      nlinarith only [hm]
  · simp

/-- MVT connection; only one local arcsin derivative API is needed. -/
theorem slope_of_hasDerivAt
    (hHas : ∀ x ∈ Set.Ioo (-1:ℝ) 1,
      HasDerivAt Real.arcsin (1/Real.sqrt (1-x^2)) x)
    (hCont : Continuous Real.arcsin) : AsinSlope := by
  intro a b ha hab hb
  have hR0 : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
  have hR2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hRlt : Real.sqrt 2<2 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤Real.sqrt 2+2 by linarith only [hR0])
    nlinarith only [hh,hR2]
  have hDom : ∀ x ∈ Set.Ioo a b, x ∈ Set.Ioo (-1:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith only [ha,hx.1],by linarith only [hb,hx.2,hRlt]⟩
  have hfd : DifferentiableOn ℝ Real.arcsin (Set.Ioo a b) := by
    intro x hx
    exact (hHas x (hDom x hx)).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn Real.arcsin (Set.Icc a b) := hCont.continuousOn
  obtain ⟨c,hcI,hcEq⟩ := exists_deriv_eq_slope Real.arcsin hab hc hfd
  have hdC := (hHas c (hDom c hcI)).deriv
  rw [hdC] at hcEq
  have hcc := hDom c hcI
  have hcRad : 0<1-c^2 := by
    have hp := mul_pos (show 0<1-c by linarith only [hcc.2])
      (show 0<1+c by linarith only [hcc.1])
    nlinarith only [hp]
  have hr0 : 0≤Real.sqrt (1-c^2) := Real.sqrt_nonneg _
  have hr2 : (Real.sqrt (1-c^2))^2=1-c^2 := Real.sq_sqrt hcRad.le
  have hr : 0<Real.sqrt (1-c^2) := by
    by_contra! hn
    have he : Real.sqrt (1-c^2)=0 := le_antisymm hn hr0
    rw [he] at hr2
    nlinarith only [hr2,hcRad]
  refine ⟨c,hcI,(eq_div_iff hr.ne').2 ?_⟩
  have hh := (div_eq_div_iff (sub_pos.mpr hab).ne' hr.ne').1 hcEq.symm
  simpa only [one_mul] using hh

/-- Compatibility shim: different Mathlib revisions expose the pointwise
    inverse-trig derivative via interval or endpoint-nonmembership inputs. -/
theorem local_arcsin_derivative (x : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt Real.arcsin (1/Real.sqrt (1-x^2)) x := by
  first
  | simpa only [one_div,pow_two] using Real.hasDerivAt_arcsin hx
  | simpa only [one_div,pow_two] using Real.hasDerivAt_arcsin hx.1 hx.2
  | simpa only [one_div,pow_two] using Real.hasDerivAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)
  | simpa only [one_div,pow_two] using Real.hasDerivAt_arcsin (ne_of_lt hx.2) (ne_of_gt hx.1)
  | simpa only [one_div,pow_two] using (Real.hasStrictDerivAt_arcsin hx).hasDerivAt
  | simpa only [one_div,pow_two] using (Real.hasStrictDerivAt_arcsin hx.1 hx.2).hasDerivAt

theorem sharper_same_fan_angle (d σ : ℝ)
    (hd : 1<d) (hdR : d≤Real.sqrt 2) (hσ : (d+1)/2<σ) :
    2*Real.arcsin (1/(2*d)) + Real.arcsin (d/2) -
      Real.arcsin (σ/2) + Real.arcsin (d/(2*σ)) < Real.pi/2 := by
  have hm : Monotone Real.arcsin := by
    first
    | exact Real.monotone_arcsin
    | intro a b h; exact Real.arcsin_le_arcsin h
  have hHalf : Real.arcsin (1/2:ℝ)=Real.pi/6 := by
    rw [← Real.sin_pi_div_six]
    first
    | exact Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    | exact Real.arcsin_sin ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  exact main_of_increment
    (increment_of_slope (slope_of_hasDerivAt local_arcsin_derivative Real.continuous_arcsin))
    hm hHalf d σ hd hdR hσ

end BlueP132SameFan

#print axioms BlueP132SameFan.sharper_same_fan_angle

/- P132 ordinary a-neighbor polar angle, no asin arithmetic.
   Coordinates in this module: A=(0,0), B=(D,0), Z=(D/2,H).
   In the central-origin frame a=(h,L), b=(h,-L), z=(0,0), substitute
      x=L-qy, y=h-qx, D=2*L, H=h.
   This is orthogonal (swap/negate) after translation and sends z to (L,h).
   Suggested imports: Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse,
   Mathlib.Tactic.FieldSimp, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring. -/
namespace BlueP132OrdinaryPolar

private theorem sq_lt_of_pos_order {x y : ℝ} (hx : 0≤x) (hxy : x<y) :
    x^2<y^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0<y+x by linarith only [hx,hxy])]

private theorem nonneg_eq_of_equal_sq {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (h : x^2=y^2) : x=y := by
  rcases lt_trichotomy x y with hxy|hxy|hyx
  · exact (ne_of_lt (sq_lt_of_pos_order hx hxy) h).elim
  · exact hxy
  · exact (ne_of_lt (sq_lt_of_pos_order hy hyx) h.symm).elim

private theorem ac_antitone {x y : ℝ} (h : x≤y) : Real.arccos y≤Real.arccos x := by
  first
  | exact Real.arccos_le_arccos h
  | exact Real.antitone_arccos h

private theorem ac_cos_in_range {θ : ℝ} (h0 : 0≤θ) (hπ : θ≤Real.pi) :
    Real.arccos (Real.cos θ)=θ := by
  first
  | exact Real.arccos_cos h0 hπ
  | exact Real.arccos_cos ⟨h0,hπ⟩

private theorem cos_ac_in_range {x : ℝ} (hL : -1≤x) (hU : x≤1) :
    Real.cos (Real.arccos x)=x := by
  first
  | exact Real.cos_arccos hL hU
  | exact Real.cos_arccos ⟨hL,hU⟩

private theorem ac_nonneg_half {x : ℝ} (hx : 0≤x) :
    0≤Real.arccos x ∧ Real.arccos x≤Real.pi/2 := by
  refine ⟨Real.arccos_nonneg _,?_⟩
  calc
    Real.arccos x ≤ Real.arccos 0 := ac_antitone hx
    _ = Real.pi/2 := Real.arccos_zero

/-- Arc inverse on the closed symmetric interval. This is the sign gate:
    cos(θ) only controls |θ|, not θ without a sign check. -/
theorem arccos_cos_absolute {θ : ℝ} (hL : -Real.pi≤θ) (hU : θ≤Real.pi) :
    Real.arccos (Real.cos θ)=|θ| := by
  by_cases hn : 0≤θ
  · rw [abs_of_nonneg hn]
    exact ac_cos_in_range hn hU
  · have hp : 0≤-θ := by linarith only [le_of_not_ge hn]
    rw [abs_of_neg (lt_of_not_ge hn),←Real.cos_neg θ]
    exact ac_cos_in_range hp (by linarith only [hL])

private theorem absolute_le_ac_of_cos_le {θ c : ℝ}
    (hL : -Real.pi≤θ) (hU : θ≤Real.pi) (hc : c≤Real.cos θ) :
    |θ|≤Real.arccos c := by
  rw [←arccos_cos_absolute hL hU]
  exact ac_antitone hc

/-- An ordinary point has positive horizontal component, since its
    distance to the opposite anchor is at most t<s. The sign of y determines
    which arccos branch has the correct signed sine. -/
theorem ordinary_a_construct_polar
    {t s D x y : ℝ} (ht : 0<t) (hs : t<s) (hsD : s<D)
    (hA : x^2+y^2=s^2) (hB : (x-D)^2+y^2≤t^2) :
    ∃ φ : ℝ, -(Real.pi/2)≤φ ∧ φ≤Real.pi/2 ∧
      Real.cos φ=x/s ∧ Real.sin φ=y/s := by
  have hs0 : 0<s := ht.trans hs
  have hD0 : 0<D := hs0.trans hsD
  have hS2 := sq_lt_of_pos_order ht.le hs
  have hBx : D^2+s^2-t^2≤2*D*x := by nlinarith only [hA,hB]
  have hx : 0<x := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*D by linarith only [hD0]) hn
    nlinarith only [hBx,hS2,sq_nonneg D,hh]
  have hxS : x≤s := by
    by_contra! hn
    have hh := sq_lt_of_pos_order hs0.le hn
    nlinarith only [hA,hh,sq_nonneg y]
  have hc0 : 0≤x/s := div_nonneg hx.le hs0.le
  have hc1 : x/s≤1 := (div_le_iff₀ hs0).2 (by simpa only [one_mul] using hxS)
  have hN : (x/s)^2+(y/s)^2=1 := by
    field_simp [hs0.ne'] <;> nlinarith only [hA]
  let ψ := Real.arccos (x/s)
  have hψ : 0≤ψ ∧ ψ≤Real.pi/2 := ac_nonneg_half hc0
  have hcψ : Real.cos ψ=x/s := cos_ac_in_range (by linarith only [hc0]) hc1
  have hsψ : 0≤Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith only [hψ.2,Real.pi_pos])
  have hψ2 : Real.sin ψ^2=(y/s)^2 := by
    have he := Real.sin_sq_add_cos_sq ψ
    rw [hcψ] at he
    linarith only [he,hN]
  by_cases hy : 0≤y
  · refine ⟨ψ,by linarith only [hψ.1,Real.pi_pos],hψ.2,hcψ,?_⟩
    exact nonneg_eq_of_equal_sq hsψ (div_nonneg hy hs0.le) hψ2
  · have hys : 0≤ -(y/s) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hs0.le)
    have hsneg : Real.sin ψ= -(y/s) :=
      nonneg_eq_of_equal_sq hsψ hys (by nlinarith only [hψ2])
    refine ⟨-ψ,by linarith only [hψ.2],by linarith only [hψ.1,Real.pi_pos],?_,?_⟩
    · simpa only [Real.cos_neg] using hcψ
    · rw [Real.sin_neg,hsneg,neg_neg]

/-- First-half bridge, also usable when the polar representation is
    already provided by a separate signed angle module. -/
theorem ordinary_a_polar_bounds_given
    {t s D H x y φ : ℝ} (ht : 0<t) (hs : t<s) (hsD : s<D) (hH : 0≤H)
    (hZn : (D/2)^2+H^2=t^2)
    (hA : x^2+y^2=s^2) (hB : (x-D)^2+y^2≤t^2)
    (hZ : (x-D/2)^2+(y-H)^2≤t^2)
    (hφL : -(Real.pi/2)≤φ) (hφU : φ≤Real.pi/2)
    (hcφ : Real.cos φ=x/s) (hsφ : Real.sin φ=y/s) :
    Real.arccos (D/(2*t))-Real.arccos (s/(2*t))≤φ ∧
      φ≤Real.arccos ((D^2+s^2-t^2)/(2*D*s)) := by
  have hs0 : 0<s := ht.trans hs
  have hD0 : 0<D := hs0.trans hsD
  have ht2 : 0<2*t := by linarith only [ht]
  have hDt : D/2≤t := by
    by_contra! hn
    have hh := sq_lt_of_pos_order ht.le hn
    nlinarith only [hZn,hh,sq_nonneg H]
  have hc0 : 0≤D/(2*t) := div_nonneg hD0.le ht2.le
  have hc1 : D/(2*t)≤1 := (div_le_iff₀ ht2).2 (by linarith only [hDt])
  let w := Real.arccos (D/(2*t))
  have hw : 0≤w ∧ w≤Real.pi/2 := ac_nonneg_half hc0
  have hcw : Real.cos w=D/(2*t) := cos_ac_in_range (by linarith only [hc0]) hc1
  have hNw : (D/(2*t))^2+(H/t)^2=1 := by
    field_simp [ht.ne'] <;> nlinarith only [hZn]
  have hsw0 : 0≤Real.sin w :=
    Real.sin_nonneg_of_nonneg_of_le_pi hw.1 (by linarith only [hw.2,Real.pi_pos])
  have hsw2 : Real.sin w^2=(H/t)^2 := by
    have he := Real.sin_sq_add_cos_sq w
    rw [hcw] at he
    linarith only [he,hNw]
  have hsw : Real.sin w=H/t := nonneg_eq_of_equal_sq hsw0 (div_nonneg hH ht.le) hsw2
  have hZdot : s^2≤2*(x*(D/2)+y*H) := by
    nlinarith only [hA,hZ,hZn]
  have hcos : Real.cos (φ-w)=(x*(D/2)+y*H)/(s*t) := by
    rw [Real.cos_sub,hcφ,hcw,hsφ,hsw]
    field_simp [hs0.ne',ht.ne'] <;> ring
  have hZu : s/(2*t)≤Real.cos (φ-w) := by
    rw [hcos]
    apply (div_le_div_iff₀ ht2 (mul_pos hs0 ht)).2
    nlinarith only [mul_le_mul_of_nonneg_right hZdot ht.le]
  have hZw : |φ-w|≤Real.arccos (s/(2*t)) :=
    absolute_le_ac_of_cos_le (by linarith only [hφL,hw.2])
      (by linarith only [hφU,hw.1,Real.pi_pos]) hZu
  have hBx : D^2+s^2-t^2≤2*D*x := by nlinarith only [hA,hB]
  have hBv : (D^2+s^2-t^2)/(2*D*s)≤Real.cos φ := by
    rw [hcφ]
    apply (div_le_div_iff₀ (mul_pos (show 0<2*D by linarith only [hD0]) hs0) hs0).2
    nlinarith only [mul_le_mul_of_nonneg_right hBx hs0.le]
  have hV : |φ|≤Real.arccos ((D^2+s^2-t^2)/(2*D*s)) :=
    absolute_le_ac_of_cos_le (by linarith only [hφL,Real.pi_pos])
      (by linarith only [hφU,Real.pi_pos]) hBv
  refine ⟨?_,(abs_le.mp hV).2⟩
  have hh := (abs_le.mp hZw).1
  dsimp only [w] at hh
  linarith only [hh]

theorem ordinary_a_polar_bounds
    {t s D H x y : ℝ} (ht : 0<t) (hs : t<s) (hsD : s<D) (hH : 0≤H)
    (hZn : (D/2)^2+H^2=t^2)
    (hA : x^2+y^2=s^2) (hB : (x-D)^2+y^2≤t^2)
    (hZ : (x-D/2)^2+(y-H)^2≤t^2) :
    ∃ φ : ℝ, -(Real.pi/2)≤φ ∧ φ≤Real.pi/2 ∧
      Real.cos φ=x/s ∧ Real.sin φ=y/s ∧
      Real.arccos (D/(2*t))-Real.arccos (s/(2*t))≤φ ∧
      φ≤Real.arccos ((D^2+s^2-t^2)/(2*D*s)) := by
  obtain ⟨φ,hφL,hφU,hcφ,hsφ⟩ := ordinary_a_construct_polar ht hs hsD hA hB
  obtain ⟨hl,hu⟩ := ordinary_a_polar_bounds_given ht hs hsD hH hZn hA hB hZ hφL hφU hcφ hsφ
  exact ⟨φ,hφL,hφU,hcφ,hsφ,hl,hu⟩

end BlueP132OrdinaryPolar

#print axioms BlueP132OrdinaryPolar.ordinary_a_polar_bounds_given
#print axioms BlueP132OrdinaryPolar.ordinary_a_polar_bounds

/- Optional adapter, after BlueP132ArcKernel.AnchorHyp and
   BlueP132OrdinaryPolar.ordinary_a_polar_bounds. -/
namespace BlueP132ArcKernel

theorem ordinary_a_polar_bounds_in_central_frame
    {t h L k s qx qy : ℝ} (g : AnchorHyp t h L k)
    (hs : t<s) (hsD : s<2*L)
    (hA : sqDist h L qx qy=s^2) (hB : sqDist h (-L) qx qy≤t^2)
    (hZ : sqNorm qx qy≤t^2) :
    ∃ φ : ℝ, -(Real.pi/2)≤φ ∧ φ≤Real.pi/2 ∧
      Real.cos φ=(L-qy)/s ∧ Real.sin φ=(h-qx)/s ∧
      Real.arccos ((2*L)/(2*t))-Real.arccos (s/(2*t))≤φ ∧
      φ≤Real.arccos (((2*L)^2+s^2-t^2)/(2*(2*L)*s)) := by
  have hZn : ((2*L)/2)^2+h^2=t^2 := by nlinarith only [g.hn]
  have hA' : (L-qy)^2+(h-qx)^2=s^2 := by
    unfold sqDist at hA
    linear_combination hA
  have hB' : ((L-qy)-2*L)^2+(h-qx)^2≤t^2 := by
    unfold sqDist at hB
    nlinarith only [hB]
  have hZ' : ((L-qy)-(2*L)/2)^2+((h-qx)-h)^2≤t^2 := by
    unfold sqNorm at hZ
    nlinarith only [hZ]
  exact BlueP132OrdinaryPolar.ordinary_a_polar_bounds g.ht hs hsD
    (g.hL.trans_le g.hh).le hZn hA' hB' hZ'

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.ordinary_a_polar_bounds_in_central_frame

/- P132 red-fan same-anchor obstruction, scalar angle closure.
   Append after BlueP132SameFan.sharper_same_fan_angle. No coordinate
   hypotheses or sign convention for the ordinary point are presumed here. -/
namespace BlueP132FanAngle

theorem sq_strict {x y : ℝ} (hx : 0≤x) (h : x<y) : x^2<y^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0<y+x by linarith only [hx,h])]

private theorem sq_weak {x y : ℝ} (hx : 0≤x) (h : x≤y) : x^2≤y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+x by linarith only [hx,h])]

theorem diameter_lt_two_t {t D : ℝ} (ht : 0<t) (hwide : D^2≤2*t^2) :
    D<2*t := by
  by_contra! hn
  have h := sq_weak (show 0≤2*t by linarith only [ht]) hn
  nlinarith only [h,hwide,mul_pos ht ht]

private theorem arccos_asin_shift (x : ℝ) :
    Real.arccos x=Real.pi/2-Real.arcsin x := by
  first
  | rfl
  | exact Real.arccos_eq_pi_div_two_sub_arcsin x
  | linarith only [Real.arcsin_add_arccos x]

private theorem ac_antitone {x y : ℝ} (h : x≤y) : Real.arccos y≤Real.arccos x := by
  first
  | exact Real.arccos_le_arccos h
  | exact Real.antitone_arccos h

private theorem cos_ac {x : ℝ} (hL : -1≤x) (hU : x≤1) :
    Real.cos (Real.arccos x)=x := by
  first
  | exact Real.cos_arccos hL hU
  | exact Real.cos_arccos ⟨hL,hU⟩

/-- The theta-max minus the ordinary phi-min, in the original units. -/
theorem left_endpoint_angle_gap {t s D : ℝ}
    (ht : 0<t) (hs : t<s) (hsD : s<D)
    (hgap : D+t<2*s) (hwide : D^2≤2*t^2) :
    2*Real.arcsin (t/(2*D)) + Real.arccos (s/(2*t)) - Real.arccos (D/(2*t))
      < Real.arccos (D/(2*s)) := by
  let d := D/t
  let σ := s/t
  have hs0 : 0<s := ht.trans hs
  have hD0 : 0<D := hs0.trans hsD
  have hd₁ : 1<d := (lt_div_iff₀ ht).2 (by simpa only [one_mul] using hs.trans hsD)
  have hdR : d≤Real.sqrt 2 := by
    apply (div_le_iff₀ ht).2
    by_contra! hn
    have hh := sq_strict (mul_nonneg (Real.sqrt_nonneg _) ht.le) hn
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hh
    nlinarith only [hh,hwide]
  have he₁ : (d+1)/2=(D+t)/(2*t) := by
    dsimp only [d]
    field_simp [ht.ne'] <;> ring
  have he₂ : σ=(2*s)/(2*t) := by
    dsimp only [σ]
    field_simp [ht.ne'] <;> ring
  have hσ : (d+1)/2<σ := by
    rw [he₁,he₂]
    have hP : 0<2*t := by linarith only [ht]
    exact (div_lt_div_iff₀ hP hP).2 (mul_lt_mul_of_pos_right hgap hP)
  have h := BlueP132SameFan.sharper_same_fan_angle d σ hd₁ hdR hσ
  have h1 : 1/(2*d)=t/(2*D) := by
    dsimp only [d]
    field_simp [ht.ne',hD0.ne'] <;> ring
  have h2 : d/2=D/(2*t) := by
    dsimp only [d]
    field_simp [ht.ne'] <;> ring
  have h3 : σ/2=s/(2*t) := by
    dsimp only [σ]
    field_simp [ht.ne'] <;> ring
  have h4 : d/(2*σ)=D/(2*s) := by
    dsimp only [d,σ]
    field_simp [ht.ne',hs0.ne'] <;> ring
  rw [h1,h2,h3,h4] at h
  rw [arccos_asin_shift (s/(2*t)),arccos_asin_shift (D/(2*t)),
    arccos_asin_shift (D/(2*s))]
  linarith only [h]

/-- The ordinary bracket's right end is strictly less than the forbidden
    mixed (D,s) contact angle. Arguments lie in [-1,1]; strictness can be
    attained using only antitonicity plus cos_arccos. -/
theorem right_endpoint_angle_gap {t s D : ℝ}
    (ht : 0<t) (hs : t<s) (hsD : s<D) (hwide : D^2≤2*t^2) :
    Real.arccos ((D^2+s^2-t^2)/(2*D*s)) < Real.arccos (D/(2*s)) := by
  have hs0 : 0<s := ht.trans hs
  have hD0 : 0<D := hs0.trans hsD
  have hDlt := diameter_lt_two_t ht hwide
  have h2s : 0<2*s := by linarith only [hs0]
  have h2Ds : 0<2*D*s := mul_pos (by linarith only [hD0]) hs0
  have hArg : D/(2*s)<(D^2+s^2-t^2)/(2*D*s) := by
    apply (div_lt_div_iff₀ h2s h2Ds).2
    have h2 := sq_strict ht.le hs
    nlinarith only [mul_pos (sub_pos.mpr h2) h2s]
  have hα0 : 0≤D/(2*s) := div_nonneg hD0.le h2s.le
  have hα1 : D/(2*s)≤1 := (div_le_iff₀ h2s).2 (by linarith only [hDlt,hs])
  have hv1 : (D^2+s^2-t^2)/(2*D*s)≤1 := by
    apply (div_le_iff₀ h2Ds).2
    have hds : D-s<t := by linarith only [hDlt,hs]
    have hd2 := sq_strict (sub_nonneg.mpr hsD.le) hds
    nlinarith only [hd2]
  have hCosV := cos_ac (show -1≤(D^2+s^2-t^2)/(2*D*s) by linarith only [hα0,hArg]) hv1
  have hCosA := cos_ac (show -1≤D/(2*s) by linarith only [hα0]) hα1
  refine lt_of_le_of_ne (ac_antitone hArg.le) ?_
  intro he
  have hk := congrArg Real.cos he
  rw [hCosV,hCosA] at hk
  exact hArg.ne hk.symm

/-- The desired absolute angular gap, valid even when phi is negative.
    No extra [-π/2,π/2] hypothesis is required here. -/
theorem sharper_same_fan_abs_gap {t s D θ φ : ℝ}
    (ht : 0<t) (hs : t<s) (hsD : s<D) (hgap : D+t<2*s) (hwide : D^2≤2*t^2)
    (hθ0 : 0≤θ) (hθU : θ≤2*Real.arcsin (t/(2*D)))
    (hφL : Real.arccos (D/(2*t))-Real.arccos (s/(2*t))≤φ)
    (hφU : φ≤Real.arccos ((D^2+s^2-t^2)/(2*D*s))) :
    |θ-φ|<Real.arccos (D/(2*s)) := by
  have hL := left_endpoint_angle_gap ht hs hsD hgap hwide
  have hU := right_endpoint_angle_gap ht hs hsD hwide
  apply abs_lt.mpr
  constructor
  · linarith only [hU,hφU,hθ0]
  · linarith only [hL,hφL,hθU]

end BlueP132FanAngle

#print axioms BlueP132FanAngle.sharper_same_fan_abs_gap

/- P132 concrete red-fan same-anchor obstruction. Append after
   BlueP132OrdinaryPolar and BlueP132FanAngle scalar closure.
   A=(0,0), B=(D,0), Z=(D/2,H); bulk has y≥0. -/
namespace BlueP132FanAngle

private theorem ac_cos {x : ℝ} (hx0 : 0≤x) (hxπ : x≤Real.pi) :
    Real.arccos (Real.cos x)=x := by
  first
  | exact Real.arccos_cos hx0 hxπ
  | exact Real.arccos_cos ⟨hx0,hxπ⟩

private theorem asin_mono : Monotone Real.arcsin := by
  first
  | exact Real.monotone_arcsin
  | intro a b h; exact Real.arcsin_le_arcsin h

private theorem asin_half : Real.arcsin (1/2:ℝ)=Real.pi/6 := by
  rw [←Real.sin_pi_div_six]
  first
  | exact Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  | exact Real.arcsin_sin ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩

private theorem sin_asin {x : ℝ} (hxL : -1≤x) (hxU : x≤1) :
    Real.sin (Real.arcsin x)=x := by
  first
  | exact Real.sin_arcsin hxL hxU
  | exact Real.sin_arcsin ⟨hxL,hxU⟩

/-- Red leaf Euclidean geometry. The chord to b supplies the doubled-asin
    upper angle; bulk selects the nonnegative, not reflected, angle. -/
theorem red_leaf_polar {t D x y : ℝ} (ht : 0<t) (htD : t<D)
    (hBulk : 0≤y) (hA : x^2+y^2=D^2) (hB : (x-D)^2+y^2≤t^2) :
    ∃ θ : ℝ, 0≤θ ∧ θ≤2*Real.arcsin (t/(2*D)) ∧
      Real.cos θ=x/D ∧ Real.sin θ=y/D := by
  have hD0 := ht.trans htD
  have hTx : 2*D^2-t^2≤2*D*x := by nlinarith only [hA,hB]
  have hTT := sq_strict ht.le htD
  have hx : 0<x := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*D by linarith only [hD0]) hn
    nlinarith only [hTx,hTT,hh,sq_nonneg D]
  have hxD : x≤D := by
    by_contra! hn
    have hh := sq_strict hD0.le hn
    nlinarith only [hA,hh,sq_nonneg y]
  have hx0 : 0≤x/D := div_nonneg hx.le hD0.le
  have hx1 : x/D≤1 := (div_le_iff₀ hD0).2 (by simpa only [one_mul] using hxD)
  let θ := Real.arccos (x/D)
  have hθ0 : 0≤θ := Real.arccos_nonneg _
  have hθπ : θ≤Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ=x/D := cos_ac (by linarith only [hx0]) hx1
  have hN : (x/D)^2+(y/D)^2=1 := by
    field_simp [hD0.ne'] <;> nlinarith only [hA]
  have hsin0 : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hY0 : 0≤y/D := div_nonneg hBulk hD0.le
  have hSin2 : Real.sin θ^2=(y/D)^2 := by
    have he := Real.sin_sq_add_cos_sq θ
    rw [hcos] at he
    linarith only [he,hN]
  have hsin : Real.sin θ=y/D := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (sq_strict hsin0 h).ne hSin2
    · exact (sq_strict hY0 h).ne hSin2.symm
  let u := t/(2*D)
  let T := 2*Real.arcsin u
  have hu0 : 0≤u := div_nonneg ht.le (mul_pos (by norm_num) hD0).le
  have huh : u≤(1/2:ℝ) := (div_le_iff₀ (mul_pos (by norm_num) hD0)).2
    (by linarith only [htD])
  have hA0 : 0≤Real.arcsin u := by
    calc
      0 = Real.arcsin 0 := Real.arcsin_zero.symm
      _ ≤ Real.arcsin u := asin_mono hu0
  have hAH : Real.arcsin u≤Real.pi/6 :=
    (asin_mono huh).trans_eq asin_half
  have hT0 : 0≤T := by dsimp only [T]; linarith only [hA0]
  have hTπ : T≤Real.pi := by dsimp only [T]; linarith only [hAH,Real.pi_pos]
  have hSin : Real.sin (Real.arcsin u)=u :=
    sin_asin (by linarith only [hu0]) (by linarith only [huh])
  have hTcos : Real.cos T=1-2*u^2 := by
    dsimp only [T]
    rw [Real.cos_two_mul]
    have he := Real.sin_sq_add_cos_sq (Real.arcsin u)
    rw [hSin] at he
    nlinarith only [he]
  have hTD : Real.cos T*D^2=D^2-t^2/2 := by
    rw [hTcos]
    dsimp only [u]
    field_simp [hD0.ne'] <;> ring
  have hXD : (x/D)*D^2=x*D := by field_simp [hD0.ne'] <;> ring
  have htCos : Real.cos T≤x/D := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_right hn (pow_pos hD0 2)
    nlinarith only [hTD,hXD,hTx,hh]
  have hθU : θ≤T := (ac_antitone htCos).trans_eq (ac_cos hT0 hTπ)
  exact ⟨θ,hθ0,hθU,hcos,hsin⟩

/-- Exact non-contact when the opposite-anchor chord of the red leaf lies
    at or under the third distance t. Only known geometry and signed polar
    brackets are used, not any claim distinguishing the outermost leaf. -/
theorem ordinary_a_same_fan_contact_impossible
    {t s D H qx qy lx ly : ℝ} (ht : 0<t) (hs : t<s) (hsD : s<D)
    (hgap : D+t<2*s) (hwide : D^2≤2*t^2)
    (hH : 0≤H) (hZn : (D/2)^2+H^2=t^2)
    (hqA : qx^2+qy^2=s^2) (hqB : (qx-D)^2+qy^2≤t^2)
    (hqZ : (qx-D/2)^2+(qy-H)^2≤t^2)
    (hlBulk : 0≤ly) (hlA : lx^2+ly^2=D^2) (hlB : (lx-D)^2+ly^2≤t^2)
    (hContact : (lx-qx)^2+(ly-qy)^2=s^2) : False := by
  obtain ⟨φ,_,_,hqC,hqS,hφL,hφU⟩ :=
    BlueP132OrdinaryPolar.ordinary_a_polar_bounds ht hs hsD hH hZn hqA hqB hqZ
  obtain ⟨θ,hθ0,hθU,hlC,hlS⟩ := red_leaf_polar ht (hs.trans hsD) hlBulk hlA hlB
  have hGap := sharper_same_fan_abs_gap ht hs hsD hgap hwide hθ0 hθU hφL hφU
  have hs0 := ht.trans hs
  have hD0 := hs0.trans hsD
  have hDot : D^2=2*(lx*qx+ly*qy) := by
    linear_combination hContact-hlA-hqA
  have hCos : Real.cos (θ-φ)=D/(2*s) := by
    rw [Real.cos_sub,hlC,hqC,hlS,hqS]
    field_simp [hs0.ne',hD0.ne'] <;> nlinarith only [hDot]
  have hTop : Real.arccos (D/(2*s))≤Real.pi := Real.arccos_le_pi _
  have hδ := abs_lt.mp hGap
  have hEq := BlueP132OrdinaryPolar.arccos_cos_absolute
    (show -Real.pi≤θ-φ by linarith only [hδ.1,hTop])
    (show θ-φ≤Real.pi by linarith only [hδ.2,hTop])
  rw [hCos] at hEq
  exact (ne_of_lt hGap) hEq.symm

end BlueP132FanAngle

#print axioms BlueP132FanAngle.ordinary_a_same_fan_contact_impossible

/- Optional adapter after the same-fan scalar and coordinate closures.
   Original central frame: z=(0,0), a=(h,L), b=(h,-L).
   A leaf e in the bulk has e_x≤h in this frame. -/
namespace BlueP132ArcKernel

theorem ordinary_a_same_fan_forces_opp_chord_big
    {t h L k s qx qy ex ey : ℝ}
    (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hgap : 2*L+t<2*s)
    (hqA : sqDist h L qx qy=s^2) (hqB : sqDist h (-L) qx qy≤t^2)
    (hqZ : sqNorm qx qy≤t^2)
    (hBulk : ex≤h) (heA : sqDist h L ex ey=(2*L)^2)
    (hcontact : sqDist qx qy ex ey=s^2) :
    t^2<sqDist h (-L) ex ey := by
  apply lt_of_not_ge
  intro heB
  have hWide : (2*L)^2≤2*t^2 := by
    have he := mul_nonneg (sub_nonneg.mpr g.hh) (show 0≤h+L by linarith only [g.hh,g.hL])
    nlinarith only [he,g.hn]
  have hZn : ((2*L)/2)^2+h^2=t^2 := by nlinarith only [g.hn]
  have hqA' : (L-qy)^2+(h-qx)^2=s^2 := by
    unfold sqDist at hqA
    linear_combination hqA
  have hqB' : ((L-qy)-2*L)^2+(h-qx)^2≤t^2 := by
    unfold sqDist at hqB
    nlinarith only [hqB]
  have hqZ' : ((L-qy)-(2*L)/2)^2+((h-qx)-h)^2≤t^2 := by
    unfold sqNorm at hqZ
    nlinarith only [hqZ]
  have heA' : (L-ey)^2+(h-ex)^2=(2*L)^2 := by
    unfold sqDist at heA
    linear_combination heA
  have heB' : ((L-ey)-2*L)^2+(h-ex)^2≤t^2 := by
    unfold sqDist at heB
    nlinarith only [heB]
  have hQe' : ((L-ey)-(L-qy))^2+((h-ex)-(h-qx))^2=s^2 := by
    unfold sqDist at hcontact
    linear_combination hcontact
  exact BlueP132FanAngle.ordinary_a_same_fan_contact_impossible
    g.ht hs hsD hgap hWide (g.hL.trans_le g.hh).le hZn
    hqA' hqB' hqZ' (sub_nonneg.mpr hBulk) heA' heB' hQe'

theorem ordinary_a_same_fan_forces_opp_blue
    {t h L k s qx qy ex ey : ℝ}
    (g : AnchorHyp t h L k) (hs : t<s) (hsD : s<2*L)
    (hgap : 2*L+t<2*s)
    (hqA : sqDist h L qx qy=s^2) (hqB : sqDist h (-L) qx qy≤t^2)
    (hqZ : sqNorm qx qy≤t^2)
    (hBulk : ex≤h) (heA : sqDist h L ex ey=(2*L)^2)
    (hcontact : sqDist qx qy ex ey=s^2)
    (hclass : sqDist h (-L) ex ey≤t^2 ∨ sqDist h (-L) ex ey=s^2) :
    sqDist h (-L) ex ey=s^2 := by
  rcases hclass with hb|hb
  · exact ((not_le_of_gt (ordinary_a_same_fan_forces_opp_chord_big
      g hs hsD hgap hqA hqB hqZ hBulk heA hcontact)) hb).elim
  · exact hb

end BlueP132ArcKernel

#print axioms BlueP132ArcKernel.ordinary_a_same_fan_forces_opp_blue

namespace BlueP132V1Assembly
open BlueP132BFrame (lensX lensY lens_metric sq_le_of_dist_le)
open BlueP132ArcKernel (sqDist ordinary_a_same_fan_forces_opp_blue)

theorem Geometry.ordinary_a_same_fan_opp_blue
    {A : Finset Plane} {D s t : ℝ} {z a b q w : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hq : q ∈ A) (hqa : dist q a = s) (hqb : dist q b ≤ t)
    (hw : w ∈ redFan A D a b) (hqw : dist q w = s) :
    dist w b = s := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  have g := F.canonical_hyp hD ht (G.third_lt.trans G.blue_lt)
  have hwb := G.left_fan_dist_opposite_le_blue hodd hw
  obtain ⟨_,hwy,_⟩ := G.redFan_left_coords F hw hwb
  have hb : lensX F w ≤ F.h := by unfold lensX; linarith only [hwy]
  obtain ⟨hqZ,hqA,hqB⟩ := F.normalized_shell_distances (p:=q)
  obtain ⟨hwZ,hwA,hwB⟩ := F.normalized_shell_distances (p:=w)
  obtain ⟨hwA',hwbne,hwa⟩ := Finset.mem_filter.mp hw
  have hwa' : sqDist F.h (D/2) (lensX F w) (lensY F w) = (2*(D/2))^2 := by
    rw [hwA,dist_comm w a,hwa]
    ring
  have hclass : sqDist F.h (-(D/2)) (lensX F w) (lensY F w) ≤ t^2 ∨
      sqDist F.h (-(D/2)) (lensX F w) (lensY F w) = s^2 := by
    rcases lt_or_eq_of_le hwb with hh|hh
    · exact Or.inl (hwB.trans_le (sq_le_of_dist_le (G.sub_blue_dist_le_third hwA' G.b_mem hh)))
    · exact Or.inr (by rw [hwB,hh])
  have hqw' : sqDist (lensX F q) (lensY F q) (lensX F w) (lensY F w) = s^2 := by
    exact (lens_metric F q w).trans (congrArg (fun d : ℝ => d^2) hqw)
  have h := ordinary_a_same_fan_forces_opp_blue g G.third_lt
    (by linarith only [G.blue_lt]) (by linarith only [G.gap])
    (by rw [hqA,hqa]) (hqB.trans_le (sq_le_of_dist_le hqb))
    (hqZ.trans_le (sq_le_of_dist_le (G.no_escape q hq))) hb hwa' hqw' hclass
  rw [hwB] at h
  have hpos : 0 < dist w b+s := add_pos_of_nonneg_of_pos dist_nonneg hs
  have hmul : (dist w b-s)*(dist w b+s)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')

theorem Geometry.ordinary_a_cannot_blue_to_left_fan_with_opposite
    {A : Finset Plane} {D s t : ℝ} {z a b q w v : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hq : q ∈ A)
    (hqa : dist q a = s) (hqb : dist q b ≤ t)
    (hw : w ∈ redFan A D a b) (hv : v ∈ redFan A D b a) (hqw : dist q w = s) :
    False :=
  G.saturated_left_anchor_pair_impossible F hodd hq hqa (hqb.trans_lt G.third_lt) hw
    (G.ordinary_a_same_fan_opp_blue F hodd hq hqa hqb hw hqw) hv hqw

theorem Geometry.outside_a_blue_requires_b_short
    {A : Finset Plane} {D s t : ℝ} {z a b q : Plane}
    (G : Geometry A D s t z a b)
    (hq : q ∈ A \ anchorCore A D s a b) (hqa : dist q a = s) : dist q b ≤ t := by
  rcases G.outside_anchorCore_class hq with ⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_⟩
  · rw [hqa] at h
    exact ((not_le_of_gt G.third_lt) h).elim
  · exact h
  · rw [hqa] at h
    exact ((not_le_of_gt G.third_lt) h).elim

theorem Geometry.outside_b_blue_requires_a_short
    {A : Finset Plane} {D s t : ℝ} {z a b q : Plane}
    (G : Geometry A D s t z a b)
    (hq : q ∈ A \ anchorCore A D s a b) (hqb : dist q b = s) : dist q a ≤ t := by
  rcases G.outside_anchorCore_class hq with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩
  · rw [hqb] at h
    exact ((not_le_of_gt G.third_lt) h).elim
  · rw [hqb] at h
    exact ((not_le_of_gt G.third_lt) h).elim
  · exact h

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.ordinary_a_same_fan_opp_blue
#print axioms BlueP132V1Assembly.Geometry.ordinary_a_cannot_blue_to_left_fan_with_opposite

/- P132 e_a=1 excludes the secondary cross pair, scalar gate.
   No trigonometric or angular statements; offline Lean draft. -/
namespace BlueP132BFrame

theorem left_saturated_bluered_cap_impossible
    {D s X Y U V Q R : ℝ}
    (hD : 0<D) (hX : D/2<X) (hU : D/2<U) (hY : 0<Y) (hV : 0<V)
    (hleft : X^2+Y^2=D^2) (hright : U^2+V^2=D^2)
    (hsat : Sq X Y D 0=s^2) (hrightShort : Sq (D-U) V 0 0≤s^2)
    (hQ : Q<D) (hR : 0≤R)
    (hBlue : Sq Q (-R) X Y=s^2) (hRed : Sq Q (-R) (D-U) V=D^2) : False := by
  unfold Sq at hsat hrightShort hBlue hRed
  have hSatEq : s^2=2*D*(D-X) := by nlinarith only [hleft,hsat]
  have hUge : X≤U := by
    by_contra! hbad
    have h := mul_pos hD (sub_pos.mpr hbad)
    nlinarith only [hrightShort,hright,hSatEq,h]
  have hVle : V≤Y := by
    by_contra! hbad
    have h₁ := mul_nonneg (sub_nonneg.mpr hUge)
      (show 0≤U+X by linarith only [hU,hX,hD])
    have h₂ := mul_pos (sub_pos.mpr hbad) (show 0<V+Y by linarith only [hV,hY])
    nlinarith only [hleft,hright,h₁,h₂]
  have hEq : (D-Q)*(X+U-D)=R*(V-Y) := by
    nlinarith only [hleft,hright,hSatEq,hBlue,hRed]
  have hLhs := mul_pos (sub_pos.mpr hQ) (show 0<X+U-D by linarith only [hX,hU])
  have hRhs := mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hVle)
  linarith only [hEq,hLhs,hRhs]

end BlueP132BFrame
/- P132 e_a=1 discrete frame adapter. Append after checked cap/fan/
   red-red geometry and new left_saturated_bluered_cap_impossible.
   New glue is an offline Lean draft. -/
namespace BlueP132BFrame

private theorem saturated_gate_frame_xy_inj {z a b p q : Plane} {D t : ℝ}
    (F : AnchorFrame z a b D t) (hx : F.X p=F.X q) (hy : F.Y p=F.Y q) : p=q := by
  have he : dist p q ^ 2=0 := by simpa [Sq,hx,hy] using (F.metric p q).symm
  have hz : dist p q*dist p q=0 := by simpa only [pow_two] using he
  exact dist_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

/-- Apply the old strict red-red half-lens in the actual anchor frame,
    with arbitrary orientation of its y axis. -/
theorem AnchorFrame.diameter_pair_opposite
    {z a b p q : Plane} {D t : ℝ} (F : AnchorFrame z a b D t) (hD : 0<D)
    (hpa_ne : p≠a) (hpb_ne : p≠b) (hqa_ne : q≠a) (hqb_ne : q≠b)
    (hpa : dist p a≤D) (hpb : dist p b≤D)
    (hqa : dist q a≤D) (hqb : dist q b≤D) (hpq : dist p q=D) :
    (0<F.Y p ∧ F.Y q<0) ∨ (F.Y p<0 ∧ 0<F.Y q) := by
  let X (w : Plane) := F.X w-D/2
  let Y (w : Plane) := F.Y w
  have HE (u v : Plane) : (X u-X v)^2+(Y u-Y v)^2=dist u v ^ 2 := by
    have hm := F.metric u v
    unfold Sq at hm
    dsimp only [X,Y]
    nlinarith only [hm]
  have hXa : X a= -D/2 := by
    dsimp only [X]
    rw [F.Xa]
    ring
  have hXb : X b=D/2 := by dsimp only [X]; rw [F.Xb]; ring
  have hYa : Y a=0 := F.Ya
  have hYb : Y b=0 := F.Yb
  have h1 (u : Plane) (hu : dist u a≤D) : (X u+D/2)^2+(Y u)^2≤D^2 := by
    have he := (HE u a).trans_le (sq_le_of_dist_le hu)
    rw [hXa,hYa] at he
    nlinarith only [he]
  have h2 (u : Plane) (hu : dist u b≤D) : (X u-D/2)^2+(Y u)^2≤D^2 := by
    have he := (HE u b).trans_le (sq_le_of_dist_le hu)
    rw [hXb,hYb] at he
    nlinarith only [he]
  have hn1 (u : Plane) (hn : u≠a) : ¬(X u= -D/2 ∧ Y u=0) := by
    rintro ⟨hx,hy⟩
    dsimp only [X] at hx
    exact hn (saturated_gate_frame_xy_inj F
      (by rw [F.Xa]; linarith only [hx]) (hy.trans F.Ya.symm))
  have hn2 (u : Plane) (hn : u≠b) : ¬(X u=D/2 ∧ Y u=0) := by
    rintro ⟨hx,hy⟩
    dsimp only [X] at hx
    exact hn (saturated_gate_frame_xy_inj F
      (by rw [F.Xb]; linarith only [hx]) (hy.trans F.Yb.symm))
  change (0<Y p ∧ Y q<0) ∨ (Y p<0 ∧ 0<Y q)
  have bad (hc : (0≤Y p ∧ 0≤Y q) ∨ (Y p≤0 ∧ Y q≤0)) : False := by
    have h := BlueP132UniqueD.same_half_diameter_lens_strict_excluding_anchors D
      (X p) (Y p) (X q) (Y q) hD (h1 p hpa) (h2 p hpb) (h1 q hqa) (h2 q hqb)
      (hn1 p hpa_ne) (hn2 p hpb_ne) (hn1 q hqa_ne) (hn2 q hqb_ne) hc
    rw [HE, hpq] at h
    exact (lt_irrefl _) h
  by_cases hp : 0<Y p
  · exact Or.inl ⟨hp,lt_of_not_ge (fun hq => bad (Or.inl ⟨hp.le,hq⟩))⟩
  · have hq : 0<Y q := lt_of_not_ge (fun hq => bad (Or.inr ⟨le_of_not_gt hp,hq⟩))
    exact Or.inr ⟨lt_of_not_ge (fun hh => bad (Or.inl ⟨hh,hq.le⟩)),hq⟩

theorem AnchorFrame.open_cap_x_bounds
    {z a b p : Plane} {D t : ℝ} (F : AnchorFrame z a b D t) (hD : 0<D)
    (hpY : F.Y p<0) (hpZ : dist p z≤t) : 0<F.X p ∧ F.X p<D := by
  have hZ := (F.metric p z).trans_le (sq_le_of_dist_le hpZ)
  rw [F.Xz,F.Yz] at hZ
  unfold Sq at hZ
  have hh : 0<F.h := by linarith only [hD,F.height_ge]
  have hPos := mul_pos (neg_pos.mpr hpY) hh
  constructor
  · by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hD.le hn
    nlinarith only [hZ,F.height_sq,hPos,hz,sq_nonneg (F.X p),sq_nonneg (F.Y p)]
  · by_contra! hn
    have hz := mul_nonneg (sub_nonneg.mpr hn) (show 0≤F.X p by linarith only [hD,hn])
    nlinarith only [hZ,F.height_sq,hPos,hz,sq_nonneg (F.Y p)]

end BlueP132BFrame

namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (AnchorFrame Sq)

theorem Geometry.left_saturated_bluered_right_impossible
    {A : Finset Plane} {D s t : ℝ} {z a b x y q : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hx : x∈redFan A D a b) (hy : y∈redFan A D b a)
    (hq : q∈A) (hqa : q≠a) (hqb : q≠b)
    (hsat : dist x b=s) (hqx : dist q x=s) (hqy : dist q y=D) : False := by
  have hD := positive_radius G.diam_mem
  have hyShort := G.right_fan_to_opposite_short hodd hy
  obtain ⟨hX,hY,hCx⟩ := G.left_fan_wide_coords F hx hsat.le
  obtain ⟨hU,hV,hCy⟩ := G.right_fan_wide_coords F hy hyShort
  obtain ⟨hyA,hya,hby⟩ := Finset.mem_filter.mp hy
  have hyb : y≠b := by
    intro he
    rw [he,dist_self] at hby
    exact (ne_of_gt hD) hby.symm
  have hOpp := F.diameter_pair_opposite hD hqa hqb hya hyb
    (G.pair_dist_le_diameter hq G.a_mem) (G.pair_dist_le_diameter hq G.b_mem)
    (G.pair_dist_le_diameter hyA G.a_mem) (G.pair_dist_le_diameter hyA G.b_mem) hqy
  have hCap : F.Y q<0 := by
    rcases hOpp with ⟨_,hN⟩ | ⟨hN,_⟩
    · exact False.elim ((not_lt_of_ge hV.le) hN)
    · exact hN
  have hQ := (F.open_cap_x_bounds hD hCap (G.no_escape q hq)).2
  have hSatSq : Sq (F.X x) (F.Y x) D 0=s^2 := by
    simpa only [F.Xb,F.Yb,hsat] using F.metric x b
  have hYSq : Sq (F.X y) (F.Y y) 0 0≤s^2 := by
    simpa only [F.Xa,F.Ya] using
      (F.metric y a).trans_le (BlueP132BFrame.sq_le_of_dist_le hyShort)
  have hqBlue : Sq (F.X q) (F.Y q) (F.X x) (F.Y x)=s^2 :=
    (F.metric q x).trans (by rw [hqx])
  have hqRed : Sq (F.X q) (F.Y q) (F.X y) (F.Y y)=D^2 :=
    (F.metric q y).trans (by rw [hqy])
  have he : D-(D-F.X y)=F.X y := by ring
  exact BlueP132BFrame.left_saturated_bluered_cap_impossible hD hX hU hY hV
    hCx hCy hSatSq (by rwa [he]) hQ (neg_nonneg.mpr hCap.le)
    (by rw [neg_neg]; exact hqBlue) (by rw [neg_neg,he]; exact hqRed)

/-- Plug in the already verified right runner-up obligation when known.
    The proof below isolates that obligation, rather than presupposing
    any additional distance or orientation for y'. -/
theorem Geometry.left_saturated_forbids_right_secondary
    {A : Finset Plane} {D s t : ℝ} {z a b x y y' q : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hx : x∈redFan A D a b) (hy : y∈redFan A D b a)
    (hq : q∈A \ anchorCore A D s a b)
    (hsat : dist x b=s) (hqx : dist q x=s)
    (runnerup_forces_red : dist q y'=s → dist q y=D)
    (hqy' : dist q y'=s) : False := by
  obtain ⟨hqa,hqb,_,_⟩ := Geometry.outside_not_in_anchorCore hq
  exact G.left_saturated_bluered_right_impossible F hodd hx hy
    (Finset.mem_sdiff.mp hq).1 hqa hqb hsat hqx (runnerup_forces_red hqy')

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_saturated_forbids_right_secondary

namespace BlueP132V1Assembly
open BlueP132WideChord (sd norm2)

theorem Geometry.two_blue_own_red_fan_no_third_diameter
    {A : Finset Plane} {D s t : ℝ} {z a b c p u v w : Plane}
    (G : Geometry A D s t z a b) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (hcu : dist u c = D) (hcv : dist v c = D) (hcw : dist w c = D)
    (hpc : dist p c ≤ s) (hpu : dist p u = s) (hpv : dist p v = s) :
    dist p w < D := by
  let X (q : Plane) := q 0-c 0
  let Y (q : Plane) := q 1-c 1
  have sr (q : Plane) : norm2 (X q) (Y q) = dist q c ^ 2 := by
    exact BlueP132WideChord.coord_sd_eq_dist_sq q c
  have st (q r : Plane) : sd (X q) (Y q) (X r) (Y r) = dist q r ^ 2 := by
    rw [← BlueP132WideChord.coord_sd_eq_dist_sq q r]
    dsimp [sd,X,Y]
    ring
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have hsep : 0 < norm2 (X u-X v) (Y u-Y v) := by
    change 0 < sd (X u) (Y u) (X v) (Y v)
    rw [st]
    exact sq_pos_of_pos (dist_pos.mpr huv)
  have ht' := BlueP132WideChord.same_red_parent_two_blue_forbids_long_to_fan
    D s (X p) (Y p) (X u) (Y u) (X v) (Y v) (X w) (Y w) hD hs G.blue_lt
    (by rw [sr,hcu]) (by rw [sr,hcv]) (by rw [sr,hcw])
    ((sr p).trans_le (BlueP132BFrame.sq_le_of_dist_le hpc)) hsep
    (by rw [st,hpu]) (by rw [st,hpv])
    ((st u v).trans_le (BlueP132BFrame.sq_le_of_dist_le (G.pair_dist_le_diameter hu hv)))
    ((st u w).trans_le (BlueP132BFrame.sq_le_of_dist_le (G.pair_dist_le_diameter hu hw)))
    ((st v w).trans_le (BlueP132BFrame.sq_le_of_dist_le (G.pair_dist_le_diameter hv hw)))
  rw [st p w] at ht'
  by_contra! hh
  have hm := mul_nonneg (sub_nonneg.mpr hh) (by linarith only [hh,hD] : 0 ≤ dist p w+D)
  nlinarith only [ht',hm]

theorem Geometry.outside_anchor_dist_le_blue
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    (hp : p ∈ A \ anchorCore A D s a b) : dist p a ≤ s ∧ dist p b ≤ s := by
  rcases G.outside_anchorCore_class hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨ha.trans G.third_lt.le, hb.trans G.third_lt.le⟩
  · exact ⟨ha.le, hb.trans G.third_lt.le⟩
  · exact ⟨ha.trans G.third_lt.le, hb.le⟩

theorem Geometry.outside_b_blue_left_leaf_is_first
    {A : Finset Plane} {D s t : ℝ} {z a b p u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hxmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b)
    (hpb : dist p b = s) (hpu : dist p u = s) : u = x := by
  have hpa := (G.outside_anchor_dist_le_blue hp).1
  obtain ⟨hna,hnb,_,_⟩ := Geometry.outside_not_in_anchorCore hp
  have hpA := (Finset.mem_sdiff.mp hp).1
  have hpbD : dist p b ≠ D := by rw [hpb]; exact ne_of_lt G.blue_lt
  rcases G.left_fan_blue_contact_extreme_or_runnerup F hodd hpA hna hnb hpbD hu hx hxmax hpu
    with h | h
  · exact h
  · obtain ⟨huA,hub,hau⟩ := Finset.mem_filter.mp hu
    obtain ⟨hxA,_,hax⟩ := Finset.mem_filter.mp hx
    have hlt := G.two_blue_own_red_fan_no_third_diameter G.b_mem huA hxA
      (Ne.symm hub) ((dist_comm b a).trans G.ab) ((dist_comm u a).trans hau)
      ((dist_comm x a).trans hax) hpa hpb hpu
    exact ((ne_of_lt hlt) h.1).elim

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.outside_b_blue_left_leaf_is_first

namespace BlueP132V1Assembly
open BlueP132BFrame (Sq)

theorem Geometry.saturated_pair_coordinates
    {A : Finset Plane} {D s t : ℝ} {z a b x y : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hx : x ∈ redFan A D a b) (hy : y ∈ redFan A D b a)
    (hxb : dist x b = s) (hya : dist y a = s) :
    F.X x+F.X y=D ∧ D*(F.X x-F.X y)=D^2-s^2 ∧ F.Y x=F.Y y := by
  have hD := positive_radius G.diam_mem
  obtain ⟨_,hYx,hxSq⟩ := G.redFan_left_coords F hx hxb.le
  obtain ⟨_,hYy,hySq⟩ := G.right_fan_wide_coords F hy hya.le
  have hxB : (F.X x-D)^2+(F.Y x)^2=s^2 := by
    simpa [Sq,F.Xb,F.Yb,hxb] using F.metric x b
  have hyA : (F.X y)^2+(F.Y y)^2=s^2 := by
    simpa [Sq,F.Xa,F.Ya,hya] using F.metric y a
  have hxMain : 2*D*F.X x=2*D^2-s^2 := by nlinarith only [hxB,hxSq]
  have hyMain : 2*D*F.X y=s^2 := by nlinarith only [hyA,hySq]
  have hXeq : F.X x+F.X y=D := by
    have hh : D*(F.X x+F.X y-D)=0 := by nlinarith only [hxMain,hyMain]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD.ne')
  have hXd : D*(F.X x-F.X y)=D^2-s^2 := by nlinarith only [hxMain,hyMain]
  have he : (F.Y x-F.Y y)*(F.Y x+F.Y y)=0 := by
    have hm : F.X x=D-F.X y := by linarith only [hXeq]
    rw [hm] at hxSq
    nlinarith only [hxSq,hySq]
  have hYeq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos hYx hYy).ne')
  exact ⟨hXeq,hXd,hYeq⟩

theorem Geometry.saturated_pair_short
    {A : Finset Plane} {D s t : ℝ} {z a b x y : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hx : x ∈ redFan A D a b) (hy : y ∈ redFan A D b a)
    (hxb : dist x b = s) (hya : dist y a = s) : dist x y < s := by
  obtain ⟨_,hXd,hY⟩ := G.saturated_pair_coordinates F hx hy hxb hya
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have ht := positive_radius G.third_mem
  have hDs := mul_pos hs (sub_pos.mpr G.blue_lt)
  have hst := mul_pos (sub_pos.mpr G.third_lt) (by linarith only [ht,G.third_lt] : 0 < s+t)
  have hwide : D^2<2*s^2 := by nlinarith only [G.wide,hst]
  have hPos : 0 < F.X x-F.X y := by
    have hd := mul_pos (sub_pos.mpr G.blue_lt) (by linarith only [hs,hD] : 0 < D+s)
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hD.le h
    nlinarith only [hm,hd,hXd]
  have hlt : F.X x-F.X y < s := by
    by_contra! hn
    have hm := mul_nonneg hD.le (sub_nonneg.mpr hn)
    nlinarith only [hm,hXd,hDs,hwide]
  have he := F.metric x y
  rw [hY] at he
  unfold Sq at he
  by_contra! h
  have hm₁ := mul_nonneg (sub_nonneg.mpr h) (by linarith only [hs,h] : 0 ≤ dist x y+s)
  have hm₂ := mul_pos (sub_pos.mpr hlt) (by linarith only [hs,hPos] : 0 < s+(F.X x-F.X y))
  nlinarith only [hm₁,hm₂,he]

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.saturated_pair_coordinates
#print axioms BlueP132V1Assembly.Geometry.saturated_pair_short
namespace BlueP132V1Assembly
open scoped Classical

theorem anchorCore_comm (A : Finset Plane) (D s : ℝ) (a b : Plane) :
    anchorCore A D s a b = anchorCore A D s b a := by
  ext p
  simp only [anchorCore,commonBlue,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_filter]
  tauto

theorem Geometry.outside_left_fan_blue_class
    {A : Finset Plane} {D s t : ℝ} {z a b q u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hq : q ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b) (hqu : dist q u = s) :
    u = x ∨
      (dist q x = D ∧ u ≠ x ∧ ∀ w ∈ (redFan A D a b).erase x, dist w b ≤ dist u b) := by
  obtain ⟨hna,hnb,_,_⟩ := Geometry.outside_not_in_anchorCore hq
  have hb := (G.outside_anchor_dist_le_blue hq).2
  have hbD : dist q b ≠ D := ne_of_lt (hb.trans_lt G.blue_lt)
  exact G.left_fan_blue_contact_extreme_or_runnerup F hodd (Finset.mem_sdiff.mp hq).1
    hna hnb hbD hu hx hmax hqu

theorem Geometry.outside_left_fan_blue_unique
    {A : Finset Plane} {D s t : ℝ} {z a b q u v x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hq : q ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D a b)
    (hx : x ∈ redFan A D a b) (hmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b)
    (hqu : dist q u = s) (hqv : dist q v = s) : u = v := by
  rcases G.outside_left_fan_blue_class F hodd hq hu hx hmax hqu with h | h <;>
    rcases G.outside_left_fan_blue_class F hodd hq hv hx hmax hqv with h' | h'
  · exact h.trans h'.symm
  · rw [h,h'.1] at hqu
    exact ((ne_of_lt G.blue_lt) hqu.symm).elim
  · rw [h',h.1] at hqv
    exact ((ne_of_lt G.blue_lt) hqv.symm).elim
  · refine G.left_fan_opposite_dist_unique hodd hu hv (le_antisymm ?_ ?_)
    · exact h'.2.2 _ (Finset.mem_erase.mpr ⟨h.2.1,hu⟩)
    · exact h.2.2 _ (Finset.mem_erase.mpr ⟨h'.2.1,hv⟩)

theorem Geometry.outside_left_fan_runnerup_is_red_to_first
    {A : Finset Plane} {D s t : ℝ} {z a b q u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hq : q ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b) (hne : u ≠ x)
    (hqu : dist q u = s) : dist q x = D :=
  ((G.outside_left_fan_blue_class F hodd hq hu hx hmax hqu).resolve_left hne).1

theorem Geometry.outside_cannot_blue_a_left_if_two_fans
    {A : Finset Plane} {D s t : ℝ} {z a b q u v : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D) (hq : q ∈ A \ anchorCore A D s a b)
    (hu : u ∈ redFan A D a b) (hv : v ∈ redFan A D b a)
    (hqa : dist q a = s) (hqu : dist q u = s) : False :=
  G.ordinary_a_cannot_blue_to_left_fan_with_opposite F hodd (Finset.mem_sdiff.mp hq).1
    hqa (G.outside_a_blue_requires_b_short hq hqa) hu hv hqu

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.outside_left_fan_blue_unique
#print axioms BlueP132V1Assembly.Geometry.outside_cannot_blue_a_left_if_two_fans

namespace BlueP132V1Assembly
open scoped Classical

theorem choose_second_fan (U : Finset Plane) (x b : Plane) (hx : x ∈ U) :
    ∃ x₂ ∈ U, (∀ w ∈ U.erase x, dist w b ≤ dist x₂ b) ∧
      ((U.erase x).Nonempty → x₂ ∈ U.erase x) := by
  by_cases h : (U.erase x).Nonempty
  · obtain ⟨v,hv,hm⟩ := Finset.exists_max_image (U.erase x) (fun w => dist w b) h
    exact ⟨v,Finset.mem_of_mem_erase hv,hm,fun _ => hv⟩
  · refine ⟨x,hx,?_,fun he => (h he).elim⟩
    intro w hw
    exact (h ⟨w,hw⟩).elim

theorem head_second (U : Finset Plane) (x : Plane) (hx : x ∈ U) :
    U.card ≥ 1+(if (U.erase x).Nonempty then 1 else 0) := by
  classical
  by_cases h : (U.erase x).Nonempty
  · have hc := Finset.card_pos.mpr h
    rw [Finset.card_erase_of_mem hx] at hc
    simp only [ite_eq_left h]
    omega
  · have hc := Finset.card_pos.mpr ⟨x,hx⟩
    simp only [ite_eq_right h]
    omega

theorem Geometry.two_fans_no_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hU : (redFan A D a b).Nonempty) (hV : (redFan A D b a).Nonempty)
    (hC : commonBlue A s a b = ∅) :
    (blueUp A s).card ≤ A.card := by
  classical
  let U := redFan A D a b
  let V := redFan A D b a
  let K : Finset Plane := {a,b}
  let T := anchorCore A D s a b
  let H := G.swap_anchors
  let F' := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
  have hT : T = (K ∪ U) ∪ V := by simp [T,K,U,V,anchorCore,hC]
  obtain ⟨x,hx,hxmax⟩ := Finset.exists_max_image U (fun p => dist p b) hU
  obtain ⟨y,hy,hymax⟩ := Finset.exists_max_image V (fun p => dist p a) hV
  obtain ⟨x₂,hx₂,hxmax₂,hx₂If⟩ := choose_second_fan U x b hx
  obtain ⟨y₂,hy₂,hymax₂,hy₂If⟩ := choose_second_fan V y a hy
  let eA : ℕ := if dist x b = s then 1 else 0
  let eB : ℕ := if dist y a = s then 1 else 0
  let kU : ℕ := if (U.erase x).Nonempty then 1 else 0
  let kV : ℕ := if (V.erase y).Nonempty then 1 else 0
  let sat := dist x b = s ∧ dist y a = s
  let P₀ : Finset (Finset Plane) := {{b,x},{a,y},{x,y}}
  let PU : Finset (Finset Plane) := if (U.erase x).Nonempty ∧ ¬ sat then {{x₂,y}} else ∅
  let PV : Finset (Finset Plane) := if (V.erase y).Nonempty ∧ ¬ sat then {{x,y₂}} else ∅
  let P := (P₀ ∪ PU) ∪ PV
  have hab : a ≠ b := fun h =>
    (positive_radius G.diam_mem).ne' (by simpa [h] using G.ab.symm)
  have hka : ∀ w ∈ U, w ∉ K := by
    intro w hw hk
    obtain ⟨_,hb,ha⟩ := Finset.mem_filter.mp hw
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | h
    · rw [dist_self] at ha
      exact (positive_radius G.diam_mem).ne' ha.symm
    · exact hb h
  have hkb : ∀ w ∈ V, w ∉ K := by
    intro w hw hk
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hw
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with h | rfl
    · exact ha h
    · rw [dist_self] at hb
      exact (positive_radius G.diam_mem).ne' hb.symm
  have hUV : Disjoint U V := G.red_fans_disjoint_of_no_odd hodd
  have hKU : Disjoint K U := Finset.disjoint_left.mpr (fun w hk hu => hka w hu hk)
  have hKV : Disjoint (K ∪ U) V := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    exact (Finset.mem_union.mp hw).elim (hkb w hv) (fun hu => Finset.disjoint_left.mp hUV hu hv)
  have hcard : T.card = 2+U.card+V.card := by
    rw [hT,Finset.card_union_of_disjoint hKV,Finset.card_union_of_disjoint hKU]
    simp [K,hab]
  have hUc : 1+kU ≤ U.card := head_second U x hx
  have hVc : 1+kV ≤ V.card := head_second V y hy
  have hP₀ : P₀.card ≤ 3 := by
    have h₁ := Finset.card_insert_le ({b,x} : Finset Plane) ({ {a,y}, {x,y} } : Finset (Finset Plane))
    have h₂ := Finset.card_insert_le ({a,y} : Finset Plane) ({ {x,y} } : Finset (Finset Plane))
    change P₀.card ≤ _ at h₁
    simp only [Finset.card_singleton] at h₂
    omega
  have hPU : PU.card ≤ kU := by
    dsimp [PU,kU]
    split <;> rename_i h
    · rw [if_pos h.1,Finset.card_singleton]
    · simp
  have hPV : PV.card ≤ kV := by
    dsimp [PV,kV]
    split <;> rename_i h
    · rw [if_pos h.1,Finset.card_singleton]
    · simp
  have hPadd : P.card ≤ 3+kU+kV := by
    have hh := Finset.card_union_le P₀ PU
    have hh' := Finset.card_union_le (P₀ ∪ PU) PV
    change P.card ≤ _ at hh'
    omega
  have hPsat : sat → P.card ≤ 3 := by
    intro h
    simpa [P,PU,PV,h] using hP₀
  have hL : (leftAnchorBlue A D s a b).card ≤ eA := by
    by_cases h : dist x b = s
    · simpa [eA,h] using G.leftAnchorBlue_card_le_one hodd
    · have he : leftAnchorBlue A D s a b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hwb⟩ := Finset.mem_filter.mp hw
        have hm := hxmax w hw
        rw [hwb] at hm
        exact h (le_antisymm (G.left_fan_dist_opposite_le_blue hodd hx) hm)
      simp [he,eA,h]
  have hR : (leftAnchorBlue A D s b a).card ≤ eB := by
    by_cases h : dist y a = s
    · simpa [eB,h] using H.leftAnchorBlue_card_le_one hodd
    · have he : leftAnchorBlue A D s b a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hwa⟩ := Finset.mem_filter.mp hw
        have hm := hymax w hw
        rw [hwa] at hm
        exact h (le_antisymm (H.left_fan_dist_opposite_le_blue hodd hy) hm)
      simp [he,eB,h]
  have hX : (fanCrossBlue A D s a b).card ≤ 1 := G.cross_fan_blue_card_le_one F hodd
  have hI : (innerUp A T s).card ≤ eA+eB+(fanCrossBlue A D s a b).card := by
    have hi := G.anchor_core_internal_budget F hodd
    simp only [hC,Finset.card_empty,mul_zero,add_zero] at hi
    change (innerUp A T s).card ≤ _ at hi
    omega
  have hIsat0 : sat → kU+kV=0 → (fanCrossBlue A D s a b).card = 0 := by
    intro hsat hk
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hprod,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hprod
    have hu' : p.1 = x := by
      by_contra hh
      have hn : (U.erase x).Nonempty := ⟨p.1,Finset.mem_erase.mpr ⟨hh,hu⟩⟩
      simp [kU,hn] at hk
    have hv' : p.2 = y := by
      by_contra hh
      have hn : (V.erase y).Nonempty := ⟨p.2,Finset.mem_erase.mpr ⟨hh,hv⟩⟩
      simp [kV,hn] at hk
    rw [hu',hv'] at hd
    exact (ne_of_lt (G.saturated_pair_short F hx hy hsat.1 hsat.2)) hd
  have hpay : (innerUp A T s).card + P.card ≤ T.card + 1 := by
    by_cases hsat : sat
    · have hp3 := hPsat hsat
      have hEa : eA=1 := by simp [eA,hsat.1]
      have hEb : eB=1 := by simp [eB,hsat.2]
      by_cases hk : kU+kV=0
      · have hz := hIsat0 hsat hk
        omega
      · omega
    · have he : eA+eB ≤ 1 := by
        by_cases ha : dist x b=s <;> by_cases hb : dist y a=s <;> simp_all [eA,eB,sat]
      omega
  apply G.forest_anchor_budget_suffices P _ hpay
  intro q hq u hu v hv huv
  obtain ⟨hu,huD⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,hvD⟩ := Finset.mem_filter.mp hv
  have hq' : q ∈ A \ anchorCore A D s b a := by rwa [← anchorCore_comm A D s a b]
  have classes (w : Plane) (hw : w ∈ T) : (w = a ∨ w = b) ∨ w ∈ U ∨ w ∈ V := by
    rw [hT] at hw
    simpa only [K,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hw
  have barr (w : Plane) (hw : w ∈ U) (hd : dist q w = s) :
      w = x ∨ (w=x₂ ∧ w ≠ x ∧ dist q x=D ∧ (U.erase x).Nonempty) := by
    rcases G.outside_left_fan_blue_class F hodd hq hw hx hxmax hd with he | he
    · exact Or.inl he
    · have hn : (U.erase x).Nonempty := ⟨w,Finset.mem_erase.mpr ⟨he.2.1,hw⟩⟩
      have hs := hx₂If hn
      have hEq := G.left_fan_opposite_dist_unique hodd hw hx₂
        (le_antisymm (hxmax₂ _ (Finset.mem_erase.mpr ⟨he.2.1,hw⟩)) (he.2.2 _ hs))
      exact Or.inr ⟨hEq,he.2.1,he.1,hn⟩
  have barr' (w : Plane) (hw : w ∈ V) (hd : dist q w=s) :
      w=y ∨ (w=y₂ ∧ w ≠ y ∧ dist q y=D ∧ (V.erase y).Nonempty) := by
    rcases H.outside_left_fan_blue_class F' hodd hq' hw hy hymax hd with he | he
    · exact Or.inl he
    · have hn : (V.erase y).Nonempty := ⟨w,Finset.mem_erase.mpr ⟨he.2.1,hw⟩⟩
      have hs := hy₂If hn
      have hEq := H.left_fan_opposite_dist_unique hodd hw hy₂
        (le_antisymm (hymax₂ _ (Finset.mem_erase.mpr ⟨he.2.1,hw⟩)) (he.2.2 _ hs))
      exact Or.inr ⟨hEq,he.2.1,he.1,hn⟩
  have pleft : ({b,x} : Finset Plane) ∈ P := by simp [P,P₀]
  have pright : ({a,y} : Finset Plane) ∈ P := by simp [P,P₀]
  have pcross : ({x,y} : Finset Plane) ∈ P := by simp [P,P₀]
  have swap_pair (u v : Plane) (h : ({v,u} : Finset Plane) ∈ P) :
      ({u,v} : Finset Plane) ∈ P := by simpa [Finset.pair_comm v u] using h
  have anchorU (w u : Plane) (hw : w=a ∨ w=b) (hu : u ∈ U)
      (hqw : dist q w=s) (hqu : dist q u=s) : ({w,u} : Finset Plane) ∈ P := by
    rcases hw with hw|hw
    · exact (G.outside_cannot_blue_a_left_if_two_fans F hodd hq hu hy (hw ▸ hqw) hqu).elim
    · have he := G.outside_b_blue_left_leaf_is_first F hodd hq hu hx hxmax (hw ▸ hqw) hqu
      simpa only [hw,he] using pleft
  have anchorV (w v : Plane) (hw : w=a ∨ w=b) (hv : v ∈ V)
      (hqw : dist q w=s) (hqv : dist q v=s) : ({w,v} : Finset Plane) ∈ P := by
    rcases hw with hw|hw
    · have he := H.outside_b_blue_left_leaf_is_first F' hodd hq' hv hy hymax (hw ▸ hqw) hqv
      simpa only [hw,he] using pright
    · exact (H.outside_cannot_blue_a_left_if_two_fans F' hodd hq' hv hx (hw ▸ hqw) hqv).elim
  have cross (u v : Plane) (hu : u ∈ U) (hv : v ∈ V)
      (hqu : dist q u=s) (hqv : dist q v=s) : ({u,v} : Finset Plane) ∈ P := by
    rcases barr u hu hqu with hu' | ⟨hu',huNE,hqx,hNu⟩ <;>
      rcases barr' v hv hqv with hv' | ⟨hv',hvNE,hqy,hNv⟩
    · simpa only [hu',hv'] using pcross
    · have hn : ¬ sat := by
        intro hsat
        exact G.left_saturated_forbids_right_secondary F hodd hx hy hq
          hsat.1 (hu' ▸ hqu) (fun _ => hqy) hqv
      simp [P,PV,hNv,hn,hu',hv']
    · have hn : ¬ sat := by
        intro hsat
        exact H.left_saturated_forbids_right_secondary F' hodd hy hx hq'
          hsat.2 (hv' ▸ hqv) (fun _ => hqx) hqu
      simp [P,PU,hNu,hn,hu',hv']
    · exact (G.outside_cannot_attach_to_both_fans hodd hq hx hy hqx hqy).elim
  change u ∈ T at hu
  change v ∈ T at hv
  rcases classes u hu with hu | hu | hu <;> rcases classes v hv with hv | hv | hv
  · rcases hu with h | h <;> rcases hv with h' | h'
    · exact (huv (h.trans h'.symm)).elim
    · exact (G.outside_no_double_anchor hq (h ▸ huD) (h' ▸ hvD)).elim
    · exact (G.outside_no_double_anchor hq (h' ▸ hvD) (h ▸ huD)).elim
    · exact (huv (h.trans h'.symm)).elim
  · exact anchorU u v hu hv huD hvD
  · exact anchorV u v hu hv huD hvD
  · exact swap_pair u v (anchorU v u hv hu hvD huD)
  · exact (huv (G.outside_left_fan_blue_unique F hodd hq hu hv hx hxmax huD hvD)).elim
  · exact cross u v hu hv huD hvD
  · exact swap_pair u v (anchorV v u hv hu hvD huD)
  · exact swap_pair u v (cross v u hv hu hvD huD)
  · exact (huv (H.outside_left_fan_blue_unique F' hodd hq' hu hv hy hymax huD hvD)).elim

theorem Geometry.forest_no_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) (hodd : ¬ HasOddRedCycle A D)
    (hC : commonBlue A s a b = ∅) : (blueUp A s).card ≤ A.card := by
  classical
  by_cases hu : (redFan A D a b).Nonempty <;> by_cases hv : (redFan A D b a).Nonempty
  · let F := BlueP132BFrame.make z a b D t (positive_radius G.diam_mem) G.za G.zb G.ab G.wide
    exact G.two_fans_no_common_budget F hodd hu hv hC
  · exact G.left_fan_no_common_budget hodd hu (Finset.not_nonempty_iff_eq_empty.mp hv) hC
  · have he : commonBlue A s b a = commonBlue A s a b := by
      ext p
      simp only [commonBlue,Finset.mem_filter]
      tauto
    exact G.swap_anchors.left_fan_no_common_budget hodd hv
      (Finset.not_nonempty_iff_eq_empty.mp hu) (he.trans hC)
  · exact G.no_fans_no_common_budget (Finset.not_nonempty_iff_eq_empty.mp hu)
      (Finset.not_nonempty_iff_eq_empty.mp hv) hC

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.two_fans_no_common_budget
#print axioms BlueP132V1Assembly.Geometry.forest_no_common_budget

/- P132 p0 excludes a same-red-parent outside blue double.
   Coordinate-only offline Lean draft. Squared forbidden interval is
   proved without angle functions or a coordinate normalization divisor. -/
namespace BlueP132BFrame

/-- Reflection inequality across the ray through (U,V).
    Compare longitudinal coordinates by Cauchy (squared determinant identity)
    and discard the nonpositive product of the two transverse coordinates. -/
private theorem p0_opposite_ray_lower
    {D s U V P T Q W : ℝ}
    (hD : 0<D) (hs : 0<s) (hsD : s<D)
    (hx : U^2+V^2=D^2) (hp : P^2+T^2=s^2)
    (hQx : Sq Q W U V=s^2) (hqMin : (D-s)^2≤Q^2+W^2)
    (hsideP : 0≤U*T-V*P) (hsideQ : U*W-V*Q≤0) :
    (2*s-D)^2≤Sq Q W P T := by
  let a := U*P+V*T
  let b := U*Q+V*W
  let ip := Q*P+W*T
  have hLin : 2*b=Q^2+W^2+D^2-s^2 := by
    unfold Sq at hQx
    dsimp only [b]
    nlinarith only [hQx,hx]
  have hLB : 0≤b := by
    have hdif := mul_pos (sub_pos.mpr hsD) (show 0<D+s by linarith only [hD,hs])
    nlinarith only [hLin,hdif,sq_nonneg Q,sq_nonneg W]
  have hA2 : a^2+(U*T-V*P)^2=D^2*s^2 := by
    dsimp only [a]
    calc
      _ = (U^2+V^2)*(P^2+T^2) := by ring
      _ = _ := by rw [hx,hp]
  have hAMax : a≤D*s := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (show 0<a+D*s by linarith only [h,mul_pos hD hs])
    nlinarith only [hA2,hm,sq_nonneg (U*T-V*P)]
  have hDot : D^2*ip=a*b+(U*T-V*P)*(U*W-V*Q) := by
    dsimp only [a,b,ip]
    linear_combination -(Q*P+W*T)*hx
  have hIP : D*ip≤s*b := by
    by_contra! hh
    have hM := mul_pos hD (sub_pos.mpr hh)
    have hLong := mul_le_mul_of_nonneg_right hAMax hLB
    have hTran := mul_nonpos_of_nonneg_of_nonpos hsideP hsideQ
    nlinarith only [hDot,hM,hLong,hTran]
  have hId : D*(Sq Q W P T-(2*s-D)^2) =
      (D-s)*(Q^2+W^2-(D-s)^2)+2*(s*b-D*ip) := by
    unfold Sq at hQx ⊢
    dsimp only [b,ip]
    linear_combination D*hp+s*hQx-s*hx
  have hFact : 0≤D*(Sq Q W P T-(2*s-D)^2) := by
    nlinarith only [hId,hIP,mul_nonneg (sub_nonneg.mpr hsD.le) (sub_nonneg.mpr hqMin)]
  by_contra! hh
  have hm := mul_pos hD (sub_pos.mpr hh)
  nlinarith only [hFact,hm]

/-- b=(D,0) and x=(U,V) are red children of a=(0,0).
    p0=(D/2,r) is the common blue point. If q=(Q,W) is blue
    to both children and within s of a, its distance to p0
    lies below s and at least 2s-D. -/
theorem common_blue_point_double_forbidden_sq
    {D s U V r Q W : ℝ}
    (hD : 0<D) (hs : 0<s) (hsD : s<D) (hwide : D^2<2*s^2)
    (hU : D/2<U) (hV : 0<V) (hx : U^2+V^2=D^2)
    (hr : 0<r) (hp : (D/2)^2+r^2=s^2)
    (hxb : Sq U V D 0≤s^2)
    (hqb : Sq Q W D 0=s^2) (hqx : Sq Q W U V=s^2)
    (hqMin : (D-s)^2≤Q^2+W^2) (hqMax : Q^2+W^2≤s^2) :
    (2*s-D)^2≤Sq Q W (D/2) r ∧ Sq Q W (D/2) r<s^2 := by
  have hU0 : 0<U := by linarith only [hD,hU]
  have hUD : U<D := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0≤U+D by linarith only [hU0,hD])
    nlinarith only [hm,hx,sq_pos_of_pos hV]
  have hs2 : s^2<D^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hsD) (show 0<D+s by linarith only [hD,hs])]
  have hDtwo : D/2<s := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0≤D/2+s by linarith only [hD,hs])
    nlinarith only [hm,hwide,sq_pos_of_pos hD]
  have hPole : D^2<2*s*U := by
    have hu : 2*D^2-2*D*U≤s^2 := by
      unfold Sq at hxb
      nlinarith only [hx,hxb]
    have hpoly : 0<s^2+s*D-D^2 := by
      nlinarith only [hwide,mul_pos hD (sub_pos.mpr hDtwo)]
    have hfact := mul_pos (sub_pos.mpr hsD) hpoly
    have hu' := mul_le_mul_of_nonneg_right hu hs.le
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh hD.le
    nlinarith only [hfact,hu',hh']
  have hSideP : 0<U*r-V*(D/2) := by
    have hPole2 := mul_pos (sub_pos.mpr hPole) (show 0<2*s*U+D^2 by
      linarith only [mul_pos hs hU0,sq_pos_of_pos hD])
    have hEdge : (U*r)^2-(V*(D/2))^2=s^2*U^2-D^4/4 := by
      linear_combination U^2*hp-(D/2)^2*hx
    by_contra! hh
    have hsDiff := mul_nonneg (neg_nonneg.mpr hh)
      (show 0≤U*r+V*(D/2) by linarith only [mul_pos hU0 hr,mul_pos hV hD])
    nlinarith only [hPole2,hEdge,hsDiff]
  have hQ0 : 0<Q := by
    by_contra! hh
    have hm := mul_nonpos_of_nonneg_of_nonpos hD.le hh
    unfold Sq at hqb
    nlinarith only [hqb,hs2,hm,sq_nonneg Q,sq_nonneg W]
  have hDen : 0<D+U := by linarith only [hD,hU0]
  let l := Q/(D+U)
  have hl : 0<l := div_pos hQ0 hDen
  have hQeq : Q=l*(D+U) := (div_mul_cancel₀ Q hDen.ne').symm
  have hBis : W*V=Q*(D-U) := by
    unfold Sq at hqb hqx
    nlinarith only [hqb,hqx,hx]
  have hVnorm : V^2=(D-U)*(D+U) := by nlinarith only [hx]
  have hWmul : (W-l*V)*V=0 := by
    calc
      _ = W*V-l*V^2 := by ring
      _ = Q*(D-U)-l*((D-U)*(D+U)) := by rw [hBis,hVnorm]
      _ = 0 := by rw [hQeq]; ring
  have hWeq : W=l*V :=
    sub_eq_zero.mp ((mul_eq_zero.mp hWmul).resolve_right (ne_of_gt hV))
  have hSideQ : U*W-V*Q≤0 := by
    rw [hWeq,hQeq]
    nlinarith only [mul_pos hl (mul_pos hD hV)]
  refine ⟨p0_opposite_ray_lower hD hs hsD hx hp hqx hqMin hSideP.le hSideQ,?_⟩
  have hQidentity : Q^2+W^2=l*(Q^2+W^2+D^2-s^2) := by
    have he : Q^2+W^2+D^2-s^2=2*D*Q := by unfold Sq at hqb; nlinarith only [hqb]
    rw [he,hQeq,hWeq]
    calc
      _ = l^2*((D+U)^2+V^2) := by ring
      _ = _ := by linear_combination l^2*hx
  have hQl : Q^2+W^2≤l*D^2 := by
    rw [hQidentity]
    exact mul_le_mul_of_nonneg_left (by linarith only [hqMax]) hl.le
  have hrHalf : D/2<r := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0≤D/2+r by linarith only [hD,hr])
    nlinarith only [hm,hwide,hp]
  have hVDU : D-U<V := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0≤(D-U)+V by linarith only [hUD,hV])
    have hm' := mul_pos (sub_pos.mpr hUD) hU0
    nlinarith only [hx,hm,hm']
  have hDotLeaf : D^2/2<U*(D/2)+V*r := by
    have hm := mul_lt_mul_of_pos_left hrHalf hV
    have hm' := mul_lt_mul_of_pos_right hVDU (show 0<D/2 by linarith only [hD])
    nlinarith only [hm,hm']
  have hDotQ : l*D^2<Q*(D/2)+W*r := by
    rw [hQeq,hWeq]
    have hm := mul_lt_mul_of_pos_left hDotLeaf hl
    nlinarith only [hm]
  unfold Sq
  nlinarith only [hQl,hDotQ,hp,mul_pos hl (sq_pos_of_pos hD)]

end BlueP132BFrame
/- P132 p0 forbidden double: frozen G/frame adapter. Offline draft.
   Append after checked fan and outside classification plus scalar
   common_blue_point_double_forbidden_sq. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (AnchorFrame Sq)

/-- If p0 exists, an outside point may not be blue both to the right
    anchor b and to a red leaf of a. -/
theorem Geometry.common_blue_forbids_left_same_parent_double
    {A : Finset Plane} {D s t : ℝ} {z a b p0 x q : Plane}
    (G : Geometry A D s t z a b) (F : AnchorFrame z a b D t)
    (hodd : ¬HasOddRedCycle A D)
    (hp : p0∈A) (hpa : dist p0 a=s) (hpb : dist p0 b=s)
    (hx : x∈redFan A D a b) (hq : q∈A \ anchorCore A D s a b)
    (hqb : dist q b=s) (hqx : dist q x=s) : False := by
  have hD := positive_radius G.diam_mem
  have ht := positive_radius G.third_mem
  have hs := positive_radius G.blue_mem
  have hwide : D^2<2*s^2 := by
    have hm := mul_pos (sub_pos.mpr G.third_lt)
      (show 0<s+t by linarith only [ht,hs])
    nlinarith only [G.wide,hm]
  have hqA := (Finset.mem_sdiff.mp hq).1
  obtain ⟨hqa,hqbne,hqU,_⟩ := Geometry.outside_not_in_anchorCore hq
  have hqaNR : dist q a≠D := by
    intro h
    exact hqU (Finset.mem_filter.mpr ⟨hqA,hqbne,(dist_comm a q).trans h⟩)
  have hqShort : dist q a≤s := G.non_diameter_dist_le_blue hqA G.a_mem hqa hqaNR
  have hxb := G.left_fan_to_opposite_short hodd hx
  obtain ⟨hU,hV,hCirc⟩ := G.left_fan_wide_coords F hx hxb
  obtain ⟨hpMid,hpySq,hph⟩ := G.common_blue_anchor_coords F hp hpa hpb
  have hr : 0 < F.Y p0 := by linarith only [F.height_ge,hph,hD]
  have hpR : (D/2)^2+(F.Y p0)^2=s^2 := by nlinarith only [hpySq]
  have hax := (Finset.mem_filter.mp hx).2.2
  have hqLower : D-s≤dist q a := by
    have h := dist_triangle a q x
    rw [hax,dist_comm a q,hqx] at h
    linarith only [h]
  have hqSq : (F.X q)^2+(F.Y q)^2=dist q a ^ 2 := by
    simpa [Sq,F.Xa,F.Ya] using F.metric q a
  have hqMin : (D-s)^2≤(F.X q)^2+(F.Y q)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hqLower)
      (show 0≤dist q a+(D-s) by linarith only [hqLower,G.blue_lt])
    nlinarith only [hh,hqSq]
  have hqMax : (F.X q)^2+(F.Y q)^2≤s^2 :=
    hqSq.trans_le (BlueP132BFrame.sq_le_of_dist_le hqShort)
  have hxbSq : Sq (F.X x) (F.Y x) D 0≤s^2 := by
    simpa only [F.Xb,F.Yb] using
      (F.metric x b).trans_le (BlueP132BFrame.sq_le_of_dist_le hxb)
  have hqbSq : Sq (F.X q) (F.Y q) D 0=s^2 := by
    simpa only [F.Xb,F.Yb,hqb] using F.metric q b
  have hqxSq : Sq (F.X q) (F.Y q) (F.X x) (F.Y x)=s^2 := by
    simpa only [hqx] using F.metric q x
  obtain ⟨hlo,hhi⟩ := BlueP132BFrame.common_blue_point_double_forbidden_sq
    hD hs G.blue_lt hwide hU hV hCirc hr hpR hxbSq hqbSq hqxSq hqMin hqMax
  rw [←hpMid,F.metric q p0] at hlo hhi
  have hLow : t<dist q p0 := by
    have hgap : t<2*s-D := by linarith only [G.gap]
    have hMul := mul_pos (sub_pos.mpr hgap)
      (show 0<2*s-D+t by linarith only [hgap,ht])
    by_contra! hh
    exact (not_lt_of_ge (BlueP132BFrame.sq_le_of_dist_le hh))
      (by nlinarith only [hlo,hMul])
  have hHigh : dist q p0<s := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0≤dist q p0+s by linarith only [hh,hs])
    nlinarith only [hm,hhi]
  have hne : q≠p0 := by
    intro he
    rw [he,dist_self] at hLow
    exact (not_lt_of_ge ht.le) hLow
  have hmem : dist q p0∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr ⟨(q,p0),Finset.mem_offDiag.mpr ⟨hqA,hp,hne⟩,rfl⟩
  exact (not_lt_of_ge (G.third_max _ hmem hHigh)) hLow

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.common_blue_forbids_left_same_parent_double

namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.left_fan_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b p₀ : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hUn : (redFan A D a b).Nonempty) (hV : redFan A D b a = ∅)
    (hp₀ : p₀ ∈ commonBlue A s a b) : (blueUp A s).card ≤ A.card := by
  classical
  let U := redFan A D a b
  let T := anchorCore A D s a b
  let C := commonBlue A s a b
  let H := G.swap_anchors
  let F' := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (fun y => dist y b) hUn
  obtain ⟨hp₀A,hp₀a,hp₀b⟩ := Finset.mem_filter.mp hp₀
  obtain ⟨hxA,hxb,hax⟩ := Finset.mem_filter.mp hx
  have hC : C = {p₀} := by
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp G.commonBlue_card_le_one q hq p₀ hp₀)
    · intro q hq
      simpa only [Finset.mem_singleton.mp hq] using hp₀
  have hT : T = ({a,b} ∪ U) ∪ {p₀} := by simp [T,U,anchorCore,hV,← hC,C]
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have hab : a ≠ b := fun h => hD.ne' (by simpa [h] using G.ab.symm)
  have hap₀ : a ≠ p₀ := fun h => hs.ne' (by simpa [h] using hp₀a.symm)
  have hbp₀ : b ≠ p₀ := fun h => hs.ne' (by simpa [h] using hp₀b.symm)
  have hax' : a ≠ x := fun h => hD.ne' (by simpa [h] using hax.symm)
  have hpx : p₀ ≠ x := by
    intro he
    rw [he,dist_comm x a,hax] at hp₀a
    exact (ne_of_lt G.blue_lt) hp₀a.symm
  have htcard : 4 ≤ T.card := by
    let R : Finset Plane := {a,b,x,p₀}
    have hR : R ⊆ T := by
      intro p hp
      change p ∈ ({a,b,x,p₀} : Finset Plane) at hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rw [hT]
      rcases hp with h|h|h|h
      · simp [h]
      · simp [h]
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (h.symm ▸ hx))))
      · simp [h]
    have hc : R.card = 4 := by
      simp [R,Finset.card_insert_of_notMem,hab,hax',hap₀,Ne.symm hxb,hbp₀,Ne.symm hpx]
    exact hc ▸ Finset.card_le_card hR
  let e : Prop := dist x b = s
  let P : Finset (Finset Plane) := {{p₀,a}} ∪ (if e then {{a,x}} else {{p₀,x}})
  have hPc : P.card ≤ 2 := by
    by_cases h : e <;>
      simpa [P,h] using
        (Finset.card_union_le ({ {p₀,a} } : Finset (Finset Plane)) (if e then {{a,x}} else {{p₀,x}}))
  have hinner : (innerUp A T s).card ≤ 3 := by
    have hi := G.anchor_core_internal_budget F hodd
    have hL := G.leftAnchorBlue_card_le_one hodd
    have hE : (leftAnchorBlue A D s b a).card = 0 := by simp [leftAnchorBlue,hV]
    have hX : (fanCrossBlue A D s a b).card = 0 := by simp [fanCrossBlue,hV]
    have hpCard : (commonBlue A s a b).card = 1 := by
      change C.card = 1
      simp [hC]
    change (innerUp A T s).card ≤ _ at hi
    omega
  apply G.forest_anchor_budget_suffices P
  · intro q hq u hu v hv huv
    obtain ⟨hu,huD⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hvD⟩ := Finset.mem_filter.mp hv
    have hqA := (Finset.mem_sdiff.mp hq).1
    have hqDist := G.outside_anchor_dist_le_blue hq
    have hclass (w : Plane) (hw : w ∈ T) : (w=a ∨ w=b) ∨ w∈U ∨ w=p₀ := by
      rw [hT] at hw
      simpa only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hw
    have swap_pair (u v : Plane) (h : ({v,u} : Finset Plane) ∈ P) :
        ({u,v} : Finset Plane) ∈ P := by simpa [Finset.pair_comm v u] using h
    have poleA : ({a,p₀} : Finset Plane) ∈ P := by
      exact swap_pair a p₀ (by simp [P])
    have anchorU (w u : Plane) (hw : w=a ∨ w=b) (hu : u∈U) (hqw : dist q w=s)
        (hqu : dist q u=s) : ({w,u} : Finset Plane) ∈ P := by
      rcases hw with hw|hw
      · have hqa := hw ▸ hqw
        have hub := G.ordinary_a_same_fan_opp_blue F hodd hqA hqa
          (G.outside_a_blue_requires_b_short hq hqa) hu hqu
        have hxe : dist x b=s := by
          have hm := hmax u hu
          rw [hub] at hm
          exact le_antisymm (G.left_fan_dist_opposite_le_blue hodd hx) hm
        have hux := G.left_fan_blue_opposite_unique hodd hu hx hub hxe
        simp [P,e,hxe,hw,hux]
      · exact (G.common_blue_forbids_left_same_parent_double F hodd hp₀A hp₀a hp₀b
          hu hq (hw ▸ hqw) hqu).elim
    have anchorPole (w : Plane) (hw : w=a ∨ w=b) (hqw : dist q w=s) (hqp : dist q p₀=s) :
        ({w,p₀} : Finset Plane) ∈ P := by
      rcases hw with hw|hw
      · simpa only [hw] using poleA
      · exact (H.common_pole_and_a_cannot_both_be_blue_to_cap F' hodd hp₀A hqA
         hp₀b hp₀a (hw ▸ hqw) hqDist.1 ((dist_comm p₀ q).trans hqp) hx).elim
    have fanPole (u : Plane) (hu : u∈U) (hqu : dist q u=s) (hqp : dist q p₀=s) :
        ({u,p₀} : Finset Plane) ∈ P := by
      have hux : u=x := by
        rcases G.outside_left_fan_blue_class F hodd hq hu hx hmax hqu with h|h
        · exact h
        · exact ((ne_of_lt (G.cap_blue_common_pole_not_red_to_left_fan F hodd hp₀A
            hp₀a hp₀b hqDist.1 hqDist.2 ((dist_comm p₀ q).trans hqp) hx)) h.1).elim
      have hsat : ¬ e := by
        intro he
        have hq₁ : p₀ ∈ neighborsAt A s q := Finset.mem_filter.mpr ⟨hp₀A,hqp⟩
        have hq₂ : x ∈ neighborsAt A s q := Finset.mem_filter.mpr ⟨hxA,by rwa [hux] at hqu⟩
        have hb₁ : p₀ ∈ neighborsAt A s b :=
          Finset.mem_filter.mpr ⟨hp₀A,(dist_comm b p₀).trans hp₀b⟩
        have hb₂ : x ∈ neighborsAt A s b :=
          Finset.mem_filter.mpr ⟨hxA,(dist_comm b x).trans he⟩
        have he := neighbor_pairs_unique G (T:=A) (Y:=A) (fun _ h => h) (fun _ h => h)
          hqA G.b_mem hq₁ hq₂ hpx hb₁ hb₂
        exact (Geometry.outside_not_in_anchorCore hq).2.1 he
      exact swap_pair u p₀ (by simp [P,hsat,hux])
    change u ∈ T at hu
    change v ∈ T at hv
    rcases hclass u hu with hu | hu | hu <;> rcases hclass v hv with hv | hv | hv
    · rcases hu with h | h <;> rcases hv with h' | h'
      · exact (huv (h.trans h'.symm)).elim
      · exact (G.outside_no_double_anchor hq (h ▸ huD) (h' ▸ hvD)).elim
      · exact (G.outside_no_double_anchor hq (h' ▸ hvD) (h ▸ huD)).elim
      · exact (huv (h.trans h'.symm)).elim
    · exact anchorU u v hu hv huD hvD
    · rw [hv]
      exact anchorPole u hu huD (hv ▸ hvD)
    · exact swap_pair u v (anchorU v u hv hu hvD huD)
    · exact (huv (G.outside_left_fan_blue_unique F hodd hq hu hv hx hmax huD hvD)).elim
    · rw [hv]
      exact fanPole u hu huD (hv ▸ hvD)
    · rw [hu]
      exact swap_pair p₀ v (anchorPole v hv hvD (hu ▸ huD))
    · rw [hu]
      exact swap_pair p₀ v (fanPole v hv hvD (hu ▸ huD))
    · exact (huv (hu.trans hv.symm)).elim
  · change (innerUp A T s).card+P.card≤T.card+1
    omega

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.left_fan_common_budget

namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.outside_pole_left_fan_blue_requires_first_and_unsaturated
    {A : Finset Plane} {D s t : ℝ} {z a b p q u x : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A) (hpa : dist p a=s) (hpb : dist p b=s)
    (hq : q ∈ A \ anchorCore A D s a b) (hqp : dist q p=s)
    (hu : u ∈ redFan A D a b) (hx : x ∈ redFan A D a b)
    (hmax : ∀ w ∈ redFan A D a b, dist w b ≤ dist x b) (hqu : dist q u=s) :
    u=x ∧ dist x b ≠ s := by
  have hqd := G.outside_anchor_dist_le_blue hq
  have hux : u=x := by
    rcases G.outside_left_fan_blue_class F hodd hq hu hx hmax hqu with h|h
    · exact h
    · have hh := G.cap_blue_common_pole_not_red_to_left_fan F hodd hp hpa hpb
        hqd.1 hqd.2 ((dist_comm p q).trans hqp) hx
      exact ((ne_of_lt hh) h.1).elim
  refine ⟨hux,?_⟩
  intro he
  obtain ⟨hxA,_,hax⟩ := Finset.mem_filter.mp hx
  have hneq : p ≠ x := by
    intro h
    rw [h,dist_comm x a,hax] at hpa
    exact (ne_of_lt G.blue_lt) hpa.symm
  have h₁ : p ∈ neighborsAt A s q := Finset.mem_filter.mpr ⟨hp,hqp⟩
  have h₂ : x ∈ neighborsAt A s q := Finset.mem_filter.mpr ⟨hxA,by rwa [hux] at hqu⟩
  have h₃ : p ∈ neighborsAt A s b := Finset.mem_filter.mpr ⟨hp,(dist_comm b p).trans hpb⟩
  have h₄ : x ∈ neighborsAt A s b := Finset.mem_filter.mpr ⟨hxA,(dist_comm b x).trans he⟩
  have hqb := neighbor_pairs_unique G (T:=A) (Y:=A) (fun _ h => h) (fun _ h => h)
    (Finset.mem_sdiff.mp hq).1 G.b_mem h₁ h₂ hneq h₃ h₄
  exact (Geometry.outside_not_in_anchorCore hq).2.1 hqb

theorem Geometry.outside_pole_and_anchor_impossible_of_two_fans
    {A : Finset Plane} {D s t : ℝ} {z a b p q x y : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hp : p ∈ A) (hpa : dist p a=s) (hpb : dist p b=s)
    (hq : q ∈ A \ anchorCore A D s a b) (hqp : dist q p=s)
    (hx : x ∈ redFan A D a b) (hy : y ∈ redFan A D b a) :
    dist q a ≠ s ∧ dist q b ≠ s := by
  have hqd := G.outside_anchor_dist_le_blue hq
  have hqA := (Finset.mem_sdiff.mp hq).1
  have hpq := (dist_comm p q).trans hqp
  let H := G.swap_anchors
  let F' := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
  exact ⟨fun h => G.common_pole_and_a_cannot_both_be_blue_to_cap F hodd hp hqA
    hpa hpb h hqd.2 hpq hy,
    fun h => H.common_pole_and_a_cannot_both_be_blue_to_cap F' hodd hp hqA
    hpb hpa h hqd.1 hpq hx⟩

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.outside_pole_left_fan_blue_requires_first_and_unsaturated
#print axioms BlueP132V1Assembly.Geometry.outside_pole_and_anchor_impossible_of_two_fans
namespace BlueP132V1Assembly
open scoped Classical

theorem Geometry.two_fans_common_budget
    {A : Finset Plane} {D s t : ℝ} {z a b p₀ : Plane}
    (G : Geometry A D s t z a b) (F : BlueP132BFrame.AnchorFrame z a b D t)
    (hodd : ¬ HasOddRedCycle A D)
    (hU : (redFan A D a b).Nonempty) (hV : (redFan A D b a).Nonempty)
    (hp₀ : p₀ ∈ commonBlue A s a b) :
    (blueUp A s).card ≤ A.card := by
  classical
  let U := redFan A D a b
  let V := redFan A D b a
  let K : Finset Plane := {a,b}
  let T := anchorCore A D s a b
  let H := G.swap_anchors
  let F' := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
  obtain ⟨hp₀A,hp₀a,hp₀b⟩ := Finset.mem_filter.mp hp₀
  have hC : commonBlue A s a b = {p₀} := by
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp G.commonBlue_card_le_one q hq p₀ hp₀)
    · intro q hq
      simpa only [Finset.mem_singleton.mp hq] using hp₀
  have hT : T = ((K ∪ U) ∪ V) ∪ {p₀} := by simp [T,K,U,V,anchorCore,hC]
  obtain ⟨x,hx,hxmax⟩ := Finset.exists_max_image U (fun p => dist p b) hU
  obtain ⟨y,hy,hymax⟩ := Finset.exists_max_image V (fun p => dist p a) hV
  obtain ⟨x₂,hx₂,hxmax₂,hx₂If⟩ := choose_second_fan U x b hx
  obtain ⟨y₂,hy₂,hymax₂,hy₂If⟩ := choose_second_fan V y a hy
  let eA : ℕ := if dist x b=s then 1 else 0
  let eB : ℕ := if dist y a=s then 1 else 0
  let kU : ℕ := if (U.erase x).Nonempty then 1 else 0
  let kV : ℕ := if (V.erase y).Nonempty then 1 else 0
  let P₀ : Finset (Finset Plane) := {{x,y}}
  let PU : Finset (Finset Plane) := if (U.erase x).Nonempty then {{x₂,y}} else ∅
  let PV : Finset (Finset Plane) := if (V.erase y).Nonempty then {{x,y₂}} else ∅
  let PA : Finset (Finset Plane) := if dist x b=s then ∅ else {{p₀,x}}
  let PB : Finset (Finset Plane) := if dist y a=s then ∅ else {{p₀,y}}
  let P := (((P₀ ∪ PU) ∪ PV) ∪ PA) ∪ PB
  have hD := positive_radius G.diam_mem
  have hs := positive_radius G.blue_mem
  have hab : a ≠ b := fun h => hD.ne' (by simpa [h] using G.ab.symm)
  have hka : ∀ w ∈ U, w ∉ K := by
    intro w hw hk
    obtain ⟨_,hb,ha⟩ := Finset.mem_filter.mp hw
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | h
    · rw [dist_self] at ha
      exact hD.ne' ha.symm
    · exact hb h
  have hkb : ∀ w ∈ V, w ∉ K := by
    intro w hw hk
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hw
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with h | rfl
    · exact ha h
    · rw [dist_self] at hb
      exact hD.ne' hb.symm
  have hp₀K : p₀ ∉ K := by
    intro hp
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with h | h
    · rw [h,dist_self] at hp₀a
      exact hs.ne' hp₀a.symm
    · rw [h,dist_self] at hp₀b
      exact hs.ne' hp₀b.symm
  have hp₀U : p₀ ∉ U := by
    intro hp
    have hd := (Finset.mem_filter.mp hp).2.2
    rw [dist_comm a p₀,hp₀a] at hd
    exact (ne_of_lt G.blue_lt) hd
  have hp₀V : p₀ ∉ V := by
    intro hp
    have hd := (Finset.mem_filter.mp hp).2.2
    rw [dist_comm b p₀,hp₀b] at hd
    exact (ne_of_lt G.blue_lt) hd
  have hUV : Disjoint U V := G.red_fans_disjoint_of_no_odd hodd
  have hKU : Disjoint K U := Finset.disjoint_left.mpr (fun w hk hu => hka w hu hk)
  have hKV : Disjoint (K ∪ U) V := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    exact (Finset.mem_union.mp hw).elim (hkb w hv) (fun hu => Finset.disjoint_left.mp hUV hu hv)
  have hpSep : Disjoint ((K ∪ U) ∪ V) ({p₀} : Finset Plane) := by
    apply Finset.disjoint_left.mpr
    intro w hw hp
    have he := Finset.mem_singleton.mp hp
    subst w
    simp only [Finset.mem_union] at hw
    exact hw.elim (fun h => h.elim hp₀K hp₀U) hp₀V
  have hcard : T.card = 3+U.card+V.card := by
    rw [hT,Finset.card_union_of_disjoint hpSep,Finset.card_union_of_disjoint hKV,
      Finset.card_union_of_disjoint hKU]
    simp only [K,Finset.card_insert_of_notMem,Finset.mem_singleton,hab,not_false_eq_true,
      Finset.card_singleton]
    omega
  have hUc : 1+kU≤U.card := head_second U x hx
  have hVc : 1+kV≤V.card := head_second V y hy
  have hPU : PU.card≤kU := by by_cases h : (U.erase x).Nonempty <;> simp [PU,kU,h]
  have hPV : PV.card≤kV := by by_cases h : (V.erase y).Nonempty <;> simp [PV,kV,h]
  have hPA : PA.card+eA≤1 := by by_cases h : dist x b=s <;> simp [PA,eA,h]
  have hPB : PB.card+eB≤1 := by by_cases h : dist y a=s <;> simp [PB,eB,h]
  have hPc : P.card+eA+eB≤3+kU+kV := by
    have h₀ : P₀.card=1 := Finset.card_singleton _
    have h₁ := Finset.card_union_le P₀ PU
    have h₂ := Finset.card_union_le (P₀ ∪ PU) PV
    have h₃ := Finset.card_union_le ((P₀ ∪ PU) ∪ PV) PA
    have h₄ := Finset.card_union_le (((P₀ ∪ PU) ∪ PV) ∪ PA) PB
    change P.card ≤ _ at h₄
    omega
  have hL : (leftAnchorBlue A D s a b).card≤eA := by
    by_cases h : dist x b=s
    · simpa [eA,h] using G.leftAnchorBlue_card_le_one hodd
    · have he : leftAnchorBlue A D s a b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hwb⟩ := Finset.mem_filter.mp hw
        have hm := hxmax w hw
        rw [hwb] at hm
        exact h (le_antisymm (G.left_fan_dist_opposite_le_blue hodd hx) hm)
      simp [he,eA,h]
  have hR : (leftAnchorBlue A D s b a).card≤eB := by
    by_cases h : dist y a=s
    · simpa [eB,h] using H.leftAnchorBlue_card_le_one hodd
    · have he : leftAnchorBlue A D s b a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hwa⟩ := Finset.mem_filter.mp hw
        have hm := hymax w hw
        rw [hwa] at hm
        exact h (le_antisymm (H.left_fan_dist_opposite_le_blue hodd hy) hm)
      simp [he,eB,h]
  have hX : (fanCrossBlue A D s a b).card≤1 := G.cross_fan_blue_card_le_one F hodd
  have hI : (innerUp A T s).card≤eA+eB+3 := by
    have hi := G.anchor_core_internal_budget F hodd
    simp only [hC,Finset.card_singleton,mul_one] at hi
    change (innerUp A T s).card ≤ _ at hi
    omega
  have hpay : (innerUp A T s).card+P.card≤T.card+1 := by omega
  apply G.forest_anchor_budget_suffices P _ hpay
  intro q hq u hu v hv huv
  obtain ⟨hu,huD⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,hvD⟩ := Finset.mem_filter.mp hv
  have hq' : q ∈ A \ anchorCore A D s b a := by rwa [← anchorCore_comm A D s a b]
  have cls (w : Plane) (hw : w ∈ T) : (w=a ∨ w=b) ∨ w∈U ∨ w∈V ∨ w=p₀ := by
    rw [hT] at hw
    simpa only [K,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hw
  have barr (w : Plane) (hw : w ∈ U) (hd : dist q w=s) :
      w=x ∨ (w=x₂ ∧ dist q x=D ∧ (U.erase x).Nonempty) := by
    rcases G.outside_left_fan_blue_class F hodd hq hw hx hxmax hd with he | he
    · exact Or.inl he
    · have hn : (U.erase x).Nonempty := ⟨w,Finset.mem_erase.mpr ⟨he.2.1,hw⟩⟩
      have hEq := G.left_fan_opposite_dist_unique hodd hw hx₂
        (le_antisymm (hxmax₂ _ (Finset.mem_erase.mpr ⟨he.2.1,hw⟩)) (he.2.2 _ (hx₂If hn)))
      exact Or.inr ⟨hEq,he.1,hn⟩
  have barr' (w : Plane) (hw : w ∈ V) (hd : dist q w=s) :
      w=y ∨ (w=y₂ ∧ dist q y=D ∧ (V.erase y).Nonempty) := by
    rcases H.outside_left_fan_blue_class F' hodd hq' hw hy hymax hd with he | he
    · exact Or.inl he
    · have hn : (V.erase y).Nonempty := ⟨w,Finset.mem_erase.mpr ⟨he.2.1,hw⟩⟩
      have hEq := H.left_fan_opposite_dist_unique hodd hw hy₂
        (le_antisymm (hymax₂ _ (Finset.mem_erase.mpr ⟨he.2.1,hw⟩)) (he.2.2 _ (hy₂If hn)))
      exact Or.inr ⟨hEq,he.1,hn⟩
  have swap_pair (u v : Plane) (h : ({v,u} : Finset Plane) ∈ P) :
      ({u,v} : Finset Plane) ∈ P := by simpa [Finset.pair_comm v u] using h
  have anchorU (w u : Plane) (hw : w=a ∨ w=b) (hu : u∈U)
      (hqw : dist q w=s) (hqu : dist q u=s) : False := by
    rcases hw with h|h
    · exact G.outside_cannot_blue_a_left_if_two_fans F hodd hq hu hy (h ▸ hqw) hqu
    · exact G.common_blue_forbids_left_same_parent_double F hodd hp₀A hp₀a hp₀b hu hq (h ▸ hqw) hqu
  have anchorV (w v : Plane) (hw : w=a ∨ w=b) (hv : v∈V)
      (hqw : dist q w=s) (hqv : dist q v=s) : False := by
    rcases hw with h|h
    · exact H.common_blue_forbids_left_same_parent_double F' hodd hp₀A hp₀b hp₀a hv hq' (h ▸ hqw) hqv
    · exact H.outside_cannot_blue_a_left_if_two_fans F' hodd hq' hv hx (h ▸ hqw) hqv
  have anchorPole (w : Plane) (hw : w=a ∨ w=b) (hqw : dist q w=s) (hqp : dist q p₀=s) : False := by
    obtain ⟨hna,hnb⟩ := G.outside_pole_and_anchor_impossible_of_two_fans F hodd hp₀A hp₀a hp₀b hq hqp hx hy
    rcases hw with h|h
    · exact hna (h ▸ hqw)
    · exact hnb (h ▸ hqw)
  have cross (u v : Plane) (hu : u∈U) (hv : v∈V) (hqu : dist q u=s) (hqv : dist q v=s) :
      ({u,v} : Finset Plane) ∈ P := by
    rcases barr u hu hqu with hu' | ⟨hu',hxR,hNu⟩ <;> rcases barr' v hv hqv with hv' | ⟨hv',hyR,hNv⟩
    · simp [P,P₀,hu',hv']
    · simp [P,PV,hNv,hu',hv']
    · simp [P,PU,hNu,hu',hv']
    · exact (G.outside_cannot_attach_to_both_fans hodd hq hx hy hxR hyR).elim
  have poleU (u : Plane) (hu : u∈U) (hqu : dist q u=s) (hqp : dist q p₀=s) :
      ({u,p₀} : Finset Plane) ∈ P := by
    obtain ⟨he,hsat⟩ := G.outside_pole_left_fan_blue_requires_first_and_unsaturated F hodd
      hp₀A hp₀a hp₀b hq hqp hu hx hxmax hqu
    exact swap_pair u p₀ (by simp [P,PA,hsat,he])
  have poleV (v : Plane) (hv : v∈V) (hqv : dist q v=s) (hqp : dist q p₀=s) :
      ({v,p₀} : Finset Plane) ∈ P := by
    obtain ⟨he,hsat⟩ := H.outside_pole_left_fan_blue_requires_first_and_unsaturated F' hodd
      hp₀A hp₀b hp₀a hq' hqp hv hy hymax hqv
    exact swap_pair v p₀ (by simp [P,PB,hsat,he])
  change u ∈ T at hu
  change v ∈ T at hv
  rcases cls u hu with hu|hu|hu|hu <;> rcases cls v hv with hv|hv|hv|hv
  · rcases hu with h|h <;> rcases hv with h'|h'
    · exact (huv (h.trans h'.symm)).elim
    · exact (G.outside_no_double_anchor hq (h ▸ huD) (h' ▸ hvD)).elim
    · exact (G.outside_no_double_anchor hq (h' ▸ hvD) (h ▸ huD)).elim
    · exact (huv (h.trans h'.symm)).elim
  · exact (anchorU u v hu hv huD hvD).elim
  · exact (anchorV u v hu hv huD hvD).elim
  · exact (anchorPole u hu huD (hv ▸ hvD)).elim
  · exact (anchorU v u hv hu hvD huD).elim
  · exact (huv (G.outside_left_fan_blue_unique F hodd hq hu hv hx hxmax huD hvD)).elim
  · exact cross u v hu hv huD hvD
  · rw [hv]; exact poleU u hu huD (hv ▸ hvD)
  · exact (anchorV v u hv hu hvD huD).elim
  · exact swap_pair u v (cross v u hv hu hvD huD)
  · exact (huv (H.outside_left_fan_blue_unique F' hodd hq' hu hv hy hymax huD hvD)).elim
  · rw [hv]; exact poleV u hu huD (hv ▸ hvD)
  · exact (anchorPole v hv hvD (hu ▸ huD)).elim
  · rw [hu]; exact swap_pair p₀ v (poleU v hv hvD (hu ▸ huD))
  · rw [hu]; exact swap_pair p₀ v (poleV v hv hvD (hu ▸ huD))
  · exact (huv (hu.trans hv.symm)).elim

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.two_fans_common_budget

namespace BlueP132V1Assembly

theorem commonBlue_swap_anchors (A : Finset Plane) (s : ℝ) (a b : Plane) :
    commonBlue A s b a = commonBlue A s a b := by
  ext p
  simp only [commonBlue,Finset.mem_filter]
  tauto

/-- Entire acyclic red branch of the exact P132 v1 assembler. -/
theorem geometry_no_odd_ring_count : NoOddRingBound := by
  intro A D s t z a b G hodd
  classical
  by_cases hc : (commonBlue A s a b).Nonempty
  · obtain ⟨p₀,hp₀⟩ := hc
    by_cases hu : (redFan A D a b).Nonempty <;> by_cases hv : (redFan A D b a).Nonempty
    · let F := BlueP132BFrame.make z a b D t (positive_radius G.diam_mem) G.za G.zb G.ab G.wide
      exact G.two_fans_common_budget F hodd hu hv hp₀
    · let F := BlueP132BFrame.make z a b D t (positive_radius G.diam_mem) G.za G.zb G.ab G.wide
      exact G.left_fan_common_budget F hodd hu (Finset.not_nonempty_iff_eq_empty.mp hv) hp₀
    · let H := G.swap_anchors
      let F := BlueP132BFrame.make z b a D t (positive_radius G.diam_mem) H.za H.zb H.ab G.wide
      have hp' : p₀ ∈ commonBlue A s b a := by simpa only [commonBlue_swap_anchors] using hp₀
      exact H.left_fan_common_budget F hodd hv (Finset.not_nonempty_iff_eq_empty.mp hu) hp'
    · exact G.no_fans_common_budget (Finset.not_nonempty_iff_eq_empty.mp hu)
        (Finset.not_nonempty_iff_eq_empty.mp hv) hp₀
  · exact G.forest_no_common_budget hodd (Finset.not_nonempty_iff_eq_empty.mp hc)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.geometry_no_odd_ring_count

/- P132 B canonical odd-ring chord (v₀,v₁). Offline uncompiled draft.
   Imports/context: checked ring-ring geometry, arbitrary AxisFrame,
   and (for the last theorem) Geometry G. Explicit determinant adapter
   compat keeps the legacy sign convention auditable. -/
namespace BlueP132V1Assembly
open BlueP132UniqueD (side Opposite diam_pair_strict_sides)
open BlueP132BFrame (AxisFrame axisDet Sq)

private theorem canonical_opp_mul_neg {a b p q : Plane}
    (H : Opposite a b p q) : side a b p * side a b q < 0 := by
  rcases H with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact mul_neg_of_pos_of_neg h₁ h₂
  · exact mul_neg_of_neg_of_pos h₁ h₂

private theorem canonical_pos_mul_of_not_opp {a b p q : Plane}
    (hp : side a b p ≠ 0) (hq : side a b q ≠ 0)
    (H : ¬ Opposite a b p q) : 0 < side a b p * side a b q := by
  rcases lt_or_gt_of_ne hp with h₁|h₁ <;> rcases lt_or_gt_of_ne hq with h₂|h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact (H (Or.inr ⟨h₁,h₂⟩)).elim
  · exact (H (Or.inl ⟨h₁,h₂⟩)).elim
  · exact mul_pos h₁ h₂

theorem old_ring_neighbors_same_side_zero
    (A : Finset Plane) (D : ℝ) (hD : 0<D) {n : ℕ} (hn : 0<n)
    (hn3 : 3≤n) (hOdd : Odd n)
    (hdiam : ∀ p∈A,∀ q∈A,dist p q≤D)
    {v : Fin n → Plane} (hinj : Function.Injective v)
    (hmem : ∀ i,v i∈A) (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (compat : ∀ p : Plane, side (ringPoint hn v 0) (ringPoint hn v 1) p =
                            axisDet (ringPoint hn v 0) (ringPoint hn v 1) p) :
    0 < side (ringPoint hn v 0) (ringPoint hn v 1) (ringPoint hn v (n-1)) *
        side (ringPoint hn v 0) (ringPoint hn v 1) (ringPoint hn v 2) := by
  let pt := ringPoint hn v
  change 0 < side (pt 0) (pt 1) (pt (n-1)) * side (pt 0) (pt 1) (pt 2)
  have hs := ringPoint_red_next hn hred 0 hn
  change dist (pt 0) (pt 1) = D at hs
  have mem (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  by_cases h3 : n=3
  · have hi : n-1=2 := by omega
    rw [hi]
    let F := AxisFrame.make (pt 0) (pt 1) D 1 hD hs (Or.inl rfl)
    have h1 : dist (pt 2) (pt 1)=D := by rw [dist_comm]; exact step 1 (by omega)
    have h0 : dist (pt 2) (pt 0)=D := by
      have h := step 2 (by omega)
      rw [show 2+1=n by omega, show pt n=pt 0 from ringPoint_wrap hn v] at h
      exact h
    have hx := F.metric (pt 2) (pt 0)
    have hy := F.metric (pt 2) (pt 1)
    simp only [Sq,F.Xa,F.Ya,sub_zero,h0] at hx
    simp only [Sq,F.Xb,F.Yb,sub_zero,h1] at hy
    have hx2 : F.X (pt 2) = D/2 := by
      have hm : D * (F.X (pt 2) - D/2) = 0 := by nlinarith only [hx,hy]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_gt hD))
    have hnz : side (pt 0) (pt 1) (pt 2) ≠ 0 := by
      intro hz
      have hz' := (compat (pt 2)).symm.trans hz
      have hfy : F.Y (pt 2) = 0 := by rw [F.y_spec, hz', zero_div, mul_zero]
      rw [hx2,hfy] at hx
      nlinarith only [hx,sq_pos_of_pos hD]
    rcases lt_or_gt_of_ne hnz with h|h
    · exact mul_pos_of_neg_of_neg h h
    · exact mul_pos h h
  · have h5 : 5≤n := by obtain ⟨k,hk⟩ := hOdd; omega
    have oppStep (i : ℕ) (hi : 2 ≤ i) (hi' : i+1 < n) :
        Opposite (pt 0) (pt 1) (pt i) (pt (i+1)) :=
      diam_pair_strict_sides (pt 0) (pt 1) (pt i) (pt (i+1)) D
        (distinct hn (by omega) (by omega))
        (distinct (by omega) hn (by omega)) (distinct (by omega) (by omega) (by omega))
        (distinct hi' hn (by omega)) (distinct hi' (by omega) (by omega))
        hs (step i (by omega))
        (hdiam _ (mem i) _ (mem 0)) (hdiam _ (mem i) _ (mem 1))
        (hdiam _ (mem (i+1)) _ (mem 0)) (hdiam _ (mem (i+1)) _ (mem 1))
    have hq : side (pt 0) (pt 1) (pt 2) ≠ 0 := by
      rcases oppStep 2 (by omega) (by omega) with ⟨h,_⟩ | ⟨h,_⟩
      · exact ne_of_gt h
      · exact ne_of_lt h
    have hp : side (pt 0) (pt 1) (pt (n-1)) ≠ 0 := by
      have H := oppStep (n-2) (by omega) (by omega)
      rw [show n-2+1=n-1 by omega] at H
      rcases H with ⟨_,h⟩ | ⟨_,h⟩
      · exact ne_of_lt h
      · exact ne_of_gt h
    apply canonical_pos_mul_of_not_opp hp hq
    intro H
    let w (i : ℕ) := pt (2+i)
    have hOpp : Opposite (pt 0) (pt 1) (w 0) (w (n-3)) := by
      change Opposite (pt 0) (pt 1) (pt (2+0)) (pt (2+(n-3)))
      rw [Nat.add_zero,show 2+(n-3)=n-1 by omega]
      exact H.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    have hh := uncut_red_path_odd_of_opposite A D hdiam (pt 0) (pt 1)
      (mem 0) (mem 1) (distinct hn (by omega) (by omega)) hs
      w (n-3) (fun i _ => mem (2+i))
      (fun i hi =>
        ⟨distinct (by omega) hn (by omega), distinct (by omega) (by omega) (by omega)⟩)
      (fun i hi => by simpa only [w,Nat.add_assoc] using step (2+i) (by omega)) hOpp
    obtain ⟨k,hk⟩ := hOdd
    omega

/-- Once the shell argument puts both candidates on the same strict side, all
crosses are short, including overlapping old-ring leaves in a triangle. No
extra no-onward-red assumption on the cross pair itself is required. -/
theorem Geometry.interface_same_side_cross_short
    {A : Finset Plane} {D s t : ℝ} {z a₀ b₀ : Plane}
    (G : Geometry A D s t z a₀ b₀) {a b u v : Plane}
    (ha : a∈A) (hb : b∈A) (hu : u∈A) (hv : v∈A)
    (habne : a≠b) (hab : dist a b=D)
    (hua : u≠a) (hub : u≠b) (hva : v≠a) (hvb : v≠b)
    (hSame : 0 < side a b u * side a b v) :
    dist u v≤s := by
  by_cases huv : u=v
  · rw [huv,dist_self]
    have ht : 0≤t := by rw [←G.za]; exact dist_nonneg
    exact ht.trans G.third_lt.le
  have hdist : dist u v∈radii A := by
    unfold radii
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩
  apply G.blue_max _ hdist
  apply lt_of_le_of_ne (G.pair_dist_le_diameter hu hv)
  intro hRed
  have hop := diam_pair_strict_sides a b u v D habne hua hub hva hvb hab hRed
    (G.pair_dist_le_diameter hu ha) (G.pair_dist_le_diameter hu hb)
    (G.pair_dist_le_diameter hv ha) (G.pair_dist_le_diameter hv hb)
  exact (not_lt_of_ge hSame.le) (canonical_opp_mul_neg hop)

end BlueP132V1Assembly
/- P132 B: actual ring anchors are extremes of both red shells.
   Append after the checked odd-pendant exclusion, arbitrary AxisFrame,
   and shell_pos_of_le_anchor_gap. Offline uncompiled splice. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132BFrame (AxisFrame Sq axisDet sq_le_of_dist_le)

/-- Public form of the checked shell-extreme argument, with both genuine
    onward red witnesses. Reproduces the finite maximizer construction
    because the checked module's alias is private to its source file. -/
theorem Geometry.two_onward_neighbors_maximize_shell_chord
    {A : Finset Plane} {D s t : ℝ} {z a₀ b₀ c u v u₁ v₁ : Plane}
    (G : Geometry A D s t z a₀ b₀)
    (hu : u∈redShell A D c) (hv : v∈redShell A D c) (huv : u≠v)
    (hu₁ : u₁∈A) (hv₁ : v₁∈A) (hu₁c : u₁≠c) (hv₁c : v₁≠c)
    (hu₁red : dist u₁ u=D) (hv₁red : dist v₁ v=D) :
    ∀ i∈redShell A D c,∀ j∈redShell A D c,dist i j≤dist u v := by
  classical
  let E := redShell A D c
  let W := E.product E
  have hE : W.Nonempty := ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨⟨p,q⟩,hmem,hmax⟩ := Finset.exists_max_image W
    (fun p : Pairs => dist p.1 p.2) hE
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
  have hMax (i : Plane) (hi : i∈E) (j : Plane) (hj : j∈E) :
      dist i j≤dist p q := hmax (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
  have hpq : p≠q := by
    intro h
    have H := hMax u hu v hv
    rw [h,dist_self] at H
    exact (not_le_of_gt (dist_pos.mpr huv)) H
  have heu := G.red_shell_onward_contact_is_extreme hp hq hu hpq hMax hu₁ hu₁c hu₁red
  have hev := G.red_shell_onward_contact_is_extreme hp hq hv hpq hMax hv₁ hv₁c hv₁red
  intro i hi j hj
  rcases heu with h1 | h1 <;> rcases hev with h2 | h2
  · exact (huv (h1.trans h2.symm)).elim
  · simpa only [h1,h2] using hMax i hi j hj
  · simpa only [h1,h2,dist_comm q p] using hMax i hi j hj
  · exact (huv (h1.trans h2.symm)).elim

theorem Geometry.ring_shell_extremes_zero
    {A : Finset Plane} {D s t : ℝ} {z a₀ b₀ : Plane}
    (G : Geometry A D s t z a₀ b₀) {n : ℕ} (hn : 0<n) (hn3 : 3≤n)
    {v : Fin n → Plane} (hinj : Function.Injective v)
    (hmem : ∀ i,v i∈A) (hred : ∀ i,dist (v i) (v (fnext i))=D) :
    (∀ i∈redShell A D (ringPoint hn v 0),∀ j∈redShell A D (ringPoint hn v 0),
        dist i j≤dist (ringPoint hn v 1) (ringPoint hn v (n-1))) ∧
    (∀ i∈redShell A D (ringPoint hn v 1),∀ j∈redShell A D (ringPoint hn v 1),
        dist i j≤dist (ringPoint hn v 0) (ringPoint hn v 2)) := by
  let pt := ringPoint hn v
  have mem (i : ℕ) : pt i∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have step (i : ℕ) (hi : i<n) : dist (pt i) (pt (i+1))=D :=
    ringPoint_red_next hn hred i hi
  have hab := step 0 hn
  have hp : dist (pt (n-1)) (pt 0)=D := by
    have H := step (n-1) (by omega)
    rw [show n-1+1=n by omega,show pt n=pt 0 from ringPoint_wrap hn v] at H
    exact H
  have hp' : dist (pt (n-2)) (pt (n-1))=D := by
    simpa only [show n-2+1=n-1 by omega] using step (n-2) (by omega)
  have hq : dist (pt 2) (pt 1)=D := by rw [dist_comm]; exact step 1 (by omega)
  have hq' : dist (pt 3) (pt 2)=D := by rw [dist_comm]; exact step 2 (by omega)
  have h3ne : pt 3≠pt 1 := by
    by_cases h : n=3
    · rw [show 3=n by omega,show pt n=pt 0 from ringPoint_wrap hn v]
      exact distinct hn (by omega) (by omega)
    · exact distinct (by omega) (by omega) (by omega)
  constructor
  · exact G.two_onward_neighbors_maximize_shell_chord
      (Finset.mem_filter.mpr ⟨mem 1,(dist_comm _ _).trans hab⟩)
      (Finset.mem_filter.mpr ⟨mem (n-1),hp⟩)
      (distinct (by omega) (by omega) (by omega))
      (mem 2) (mem (n-2))
      (distinct (by omega) hn (by omega))
      (distinct (by omega) hn (by omega)) hq hp'
  · exact G.two_onward_neighbors_maximize_shell_chord
      (Finset.mem_filter.mpr ⟨mem 0,hab⟩)
      (Finset.mem_filter.mpr ⟨mem 2,hq⟩)
      (distinct hn (by omega) (by omega))
      (mem (n-1)) (mem 3)
      (distinct (by omega) (by omega) (by omega)) h3ne hp hq'

end BlueP132V1Assembly

namespace BlueP132BFrame.AxisFrame

theorem shell_x_lower_of_opposite_short {a b : Plane} {D σ : ℝ}
    (F : AxisFrame a b D σ) (hD : 0<D) {p : Plane}
    (hp : dist p a=D) (hpB : dist p b≤D) :
    D/2≤F.X p := by
  have h₀ := F.metric p a
  have h₁ := F.metric p b
  have h₂ := sq_le_of_dist_le hpB
  rw [←h₁] at h₂
  simp only [Sq,F.Xa,F.Ya,sub_zero,hp] at h₀
  simp only [Sq,F.Xb,F.Yb,sub_zero] at h₂
  by_contra! h
  have hh := mul_pos hD (sub_pos.mpr h)
  nlinarith only [h₀,h₂,hh]

/-- Apply the old-neighbour side transfer with x set to the OLD neighbor and
    w to the free leaf. The global shell diameter supplies the bound
    dist(w,old) ≤ dist(b,old); it does *not* assert dist(w,old) ≤ dist(b,w). -/
theorem shell_all_on_old_positive_side {A : Finset Plane} {a b old : Plane} {D σ : ℝ}
    (F : AxisFrame a b D σ) (hD : 0<D)
    (hOldA : old∈A) (hOldD : dist old a=D) (hOldB : dist old b≤D) (hY : 0<F.Y old)
    (hMax : ∀ i∈BlueP132V1Assembly.redShell A D a,
       ∀ j∈BlueP132V1Assembly.redShell A D a,dist i j≤dist b old)
    {w : Plane} (hwA : w∈A) (hwD : dist w a=D) (hwb : w≠b) :
    0<F.Y w := by
  have hX := F.shell_x_lower_of_opposite_short hD hOldD hOldB
  exact F.shell_pos_of_le_anchor_gap hD (by linarith only [hD,hX]) hY
    hOldD hwD hwb (hMax w (Finset.mem_filter.mpr ⟨hwA,hwD⟩)
                        old (Finset.mem_filter.mpr ⟨hOldA,hOldD⟩))

end BlueP132BFrame.AxisFrame
/- P132 B: weak-midpoint extension. Allows the common old leaf of a red
triangle in either group, without falsely assuming its opposite distance ≤s.
The compared larger abscissa is automatically strict; one strict slope is
enough even when the other compared/fixed points sit at the midpoint.
Append after the checked strict scalar file and AxisFrame. Offline draft. -/
namespace BlueP132BFrame

theorem closed_fan_slopes {D K X Y : ℝ}
    (hD : 0<D) (hK : 0<K) (hK2 : K^2=3)
    (hX : D/2≤X) (hY : 0<Y) (hC : X^2+Y^2=D^2) :
    X<D ∧ Y≤K*X ∧ K*(D-X)≤Y := by
  have hx0 : 0<X := by linarith only [hD,hX]
  have hxD : X<D := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0≤X+D by linarith only [hx0,hD])
    nlinarith only [hC,hm,sq_pos_of_pos hY]
  have hs := mul_nonneg (show 0≤2*X-D by linarith only [hX])
    (show 0≤2*X+D by linarith only [hx0,hD])
  have hkX : (K*X)^2 = 3*X^2 := by linear_combination X^2*hK2
  have h1 : Y≤K*X := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h)
      (show 0<Y+K*X by linarith only [hY,mul_pos hK hx0])
    nlinarith only [hC,hs,hkX,hm]
  have hkDX : (K*(D-X))^2=3*(D-X)^2 := by linear_combination (D-X)^2*hK2
  have h2 : K*(D-X)≤Y := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h)
      (show 0<K*(D-X)+Y by linarith only [hY,mul_pos hK (sub_pos.mpr hxD)])
    have hh := mul_nonneg (sub_nonneg.mpr hxD.le) (show 0≤4*X-2*D by linarith only [hX])
    nlinarith only [hC,hkDX,hm,hh]
  exact ⟨hxD,h1,h2⟩

/-- Increasing aperture means decreasing x on the left fan.
    The squared distance to a fixed right-fan leaf strictly decreases. -/
theorem cross_fan_monotone_left_sq_closed
    {D K X₁ Y₁ X₂ Y₂ X Y : ℝ}
    (hD : 0<D) (hK : 0<K) (hK2 : K^2=3)
    (hX₁ : D/2≤X₁) (hX₂ : D/2≤X₂) (hX : D/2≤X)
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hY : 0<Y)
    (hC₁ : X₁^2+Y₁^2=D^2) (hC₂ : X₂^2+Y₂^2=D^2) (hC : X^2+Y^2=D^2)
    (hord : X₂<X₁) :
    Sq X₂ Y₂ (D-X) Y < Sq X₁ Y₁ (D-X) Y := by
  have hX₁' := hX₂.trans_lt hord
  obtain ⟨_,hy₁,_⟩ := wide_fan_slopes hD hK hK2 hX₁' hY₁ hC₁
  obtain ⟨_,hy₂,_⟩ := closed_fan_slopes hD hK hK2 hX₂ hY₂ hC₂
  obtain ⟨hxD,_,hy⟩ := closed_fan_slopes hD hK hK2 hX hY hC
  have hxsum : 0<X₁+X₂ := by linarith only [hD,hX₁,hX₂]
  have hxgap : 0<X₁-X₂ := sub_pos.mpr hord
  have hyord : Y₁<Y₂ := by
    by_contra! hbad
    have hmx := mul_pos hxgap hxsum
    have hmy := mul_nonneg (sub_nonneg.mpr hbad)
      (show 0≤Y₁+Y₂ by linarith only [hY₁,hY₂])
    nlinarith only [hC₁,hC₂,hmx,hmy]
  have hygap : 0<Y₂-Y₁ := sub_pos.mpr hyord
  have hEq : (X₁-X₂)*(X₁+X₂)=(Y₂-Y₁)*(Y₂+Y₁) := by
    linear_combination hC₁-hC₂
  have hxcomp : X₁-X₂<K*(Y₂-Y₁) := by
    have hycomp : Y₂+Y₁<K*(X₁+X₂) := by nlinarith only [hy₁,hy₂]
    have hm := mul_lt_mul_of_pos_left hycomp hygap
    by_contra! hn
    have hn' := mul_le_mul_of_nonneg_right hn hxsum.le
    nlinarith only [hEq,hm,hn']
  have h₁ := mul_lt_mul_of_pos_right hxcomp (sub_pos.mpr hxD)
  have h₂ := mul_le_mul_of_nonneg_right hy hygap.le
  unfold Sq
  nlinarith only [hC₁,hC₂,h₁,h₂]

end BlueP132BFrame

namespace BlueP132BFrame
namespace AxisFrame

variable {a b : Plane} {D σ : ℝ}

/-- Shell membership in one common oriented frame; the opposite endpoint may be at D. -/
def ClosedGroupA (F : AxisFrame a b D σ) (u : Plane) : Prop :=
  dist u a = D ∧ dist u b ≤ D ∧ 0 < F.Y u

def ClosedGroupB (F : AxisFrame a b D σ) (v : Plane) : Prop :=
  dist v b = D ∧ dist v a ≤ D ∧ 0 < F.Y v

/-- A-leaf: weak midpoint bound allows the actual common third point of a triangle. -/
theorem closedGroupA_shape (F : AxisFrame a b D σ) (hD : 0 < D) 
    {u : Plane} (hu : F.ClosedGroupA u) :
    D/2 ≤ F.X u ∧ 0 < F.Y u ∧ (F.X u)^2+(F.Y u)^2 = D^2 := by
  obtain ⟨hred,hshort,hY⟩ := hu
  have ha := F.metric u a
  have hb := F.metric u b
  simp only [Sq, F.Xa, F.Ya, sub_zero, hred] at ha
  simp only [Sq, F.Xb, F.Yb, sub_zero] at hb
  have hbs := sq_le_of_dist_le hshort
  refine ⟨?_,hY,ha⟩
  by_contra! h
  have hp := mul_pos hD (show 0 < D-2*F.X u by linarith only [h])
  nlinarith only [ha,hb,hbs,hp]

/-- B-leaf uses the reflected x'=D-x, so the same scalar theorem applies. -/
theorem closedGroupB_shape (F : AxisFrame a b D σ) (hD : 0 < D) 
    {v : Plane} (hv : F.ClosedGroupB v) :
    D/2 ≤ D-F.X v ∧ 0 < F.Y v ∧ (D-F.X v)^2+(F.Y v)^2 = D^2 := by
  obtain ⟨hred,hshort,hY⟩ := hv
  have ha := F.metric v a
  have hb := F.metric v b
  simp only [Sq, F.Xa, F.Ya, sub_zero] at ha
  simp only [Sq, F.Xb, F.Yb, sub_zero, hred] at hb
  have has := sq_le_of_dist_le hshort
  have hc : (D-F.X v)^2+(F.Y v)^2 = D^2 := by
    nlinarith only [hb]
  refine ⟨?_,hY,hc⟩
  by_contra! h
  have hp := mul_pos hD (show 0 < 2*F.X v-D by linarith only [h])
  nlinarith only [ha,hb,has,hp]

/-- With the B-leaf fixed, increasing the A-leaf coordinate strictly
    increases the squared cross distance. -/
theorem closedGroupA_gap_strict (F : AxisFrame a b D σ) (hD : 0 < D) 
    {u₁ u₂ v : Plane} (hu₁ : F.ClosedGroupA u₁) (hu₂ : F.ClosedGroupA u₂)
    (hv : F.ClosedGroupB v) (hord : F.X u₁ < F.X u₂) :
    dist u₁ v ^ 2 < dist u₂ v ^ 2 := by
  obtain ⟨hx₁,hy₁,hc₁⟩ := F.closedGroupA_shape hD hu₁
  obtain ⟨hx₂,hy₂,hc₂⟩ := F.closedGroupA_shape hD hu₂
  obtain ⟨hxv,hyv,hcv⟩ := F.closedGroupB_shape hD hv
  let K : ℝ := Real.sqrt 3
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : K^2 = 3 := Real.sq_sqrt (by norm_num)
  have hh := cross_fan_monotone_left_sq_closed hD hK0 hK2
    hx₂ hx₁ hxv hy₂ hy₁ hyv hc₂ hc₁ hcv hord
  have hx : D-(D-F.X v)=F.X v := by ring
  rw [hx, F.metric u₁ v, F.metric u₂ v] at hh
  exact hh

private theorem closed_mirror_sq (F : AxisFrame a b D σ) (u v : Plane) :
    Sq (D-F.X v) (F.Y v) (D-F.X u) (F.Y u) = dist u v ^ 2 := by
  rw [← F.metric u v]
  unfold Sq
  ring

/-- With the A-leaf fixed, increasing the reflected B-leaf coordinate
    likewise strictly increases the squared cross distance. -/
theorem closedGroupB_gap_strict (F : AxisFrame a b D σ) (hD : 0 < D) 
    {u v₁ v₂ : Plane} (hu : F.ClosedGroupA u) (hv₁ : F.ClosedGroupB v₁)
    (hv₂ : F.ClosedGroupB v₂) (hord : D-F.X v₁ < D-F.X v₂) :
    dist u v₁ ^ 2 < dist u v₂ ^ 2 := by
  obtain ⟨hxu,hyu,hcu⟩ := F.closedGroupA_shape hD hu
  obtain ⟨hx₁,hy₁,hc₁⟩ := F.closedGroupB_shape hD hv₁
  obtain ⟨hx₂,hy₂,hc₂⟩ := F.closedGroupB_shape hD hv₂
  let K : ℝ := Real.sqrt 3
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : K^2 = 3 := Real.sq_sqrt (by norm_num)
  have hh := cross_fan_monotone_left_sq_closed hD hK0 hK2
    hx₂ hx₁ hxu hy₂ hy₁ hyu hc₂ hc₁ hcu hord
  rw [F.closed_mirror_sq u v₁, F.closed_mirror_sq u v₂] at hh
  exact hh

private theorem closed_circle_y_unique {X₁ X₂ Y₁ Y₂ : ℝ}
    (hX : X₁ = X₂) (hy₁ : 0 < Y₁) (hy₂ : 0 < Y₂)
    (hc₁ : X₁^2+Y₁^2 = D^2) (hc₂ : X₂^2+Y₂^2 = D^2) : Y₁ = Y₂ := by
  rw [hX] at hc₁
  have hp : (Y₁-Y₂)*(Y₁+Y₂) = 0 := by nlinarith only [hc₁,hc₂]
  rcases mul_eq_zero.mp hp with hd|hs
  · exact sub_eq_zero.mp hd
  · linarith only [hs,hy₁,hy₂]

private theorem closed_of_coords_eq (F : AxisFrame a b D σ) {u v : Plane}
    (hx : F.X u = F.X v) (hy : F.Y u = F.Y v) : u = v := by
  have hh : dist u v ^ 2 = 0 := by
    rw [← F.metric u v,hx,hy]
    simp [Sq]
  apply dist_eq_zero.mp
  by_contra h
  have hp : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  exact (ne_of_gt (sq_pos_of_pos hp)) hh

/-- Two blue edges of length s on the same interface must have the same
    oriented endpoints. The other two cross pairs are only assumed short;
    all combinations, including coincidences, are allowed. -/
theorem one_blue_per_closed_interface (F : AxisFrame a b D σ)
    (hD : 0 < D) {s : ℝ} {u₁ u₂ v₁ v₂ : Plane}
    (hu₁ : F.ClosedGroupA u₁) (hu₂ : F.ClosedGroupA u₂)
    (hv₁ : F.ClosedGroupB v₁) (hv₂ : F.ClosedGroupB v₂)
    (h11 : dist u₁ v₁ = s) (h22 : dist u₂ v₂ = s)
    (h12 : dist u₁ v₂ ≤ s) (h21 : dist u₂ v₁ ≤ s) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hs12 := sq_le_of_dist_le h12
  have hs21 := sq_le_of_dist_le h21
  have huX : F.X u₁ = F.X u₂ := by
    rcases lt_trichotomy (F.X u₁) (F.X u₂) with h|h|h
    · have bad := F.closedGroupA_gap_strict hD hu₁ hu₂ hv₁ h
      rw [h11] at bad
      exact (not_lt_of_ge hs21 bad).elim
    · exact h
    · have bad := F.closedGroupA_gap_strict hD hu₂ hu₁ hv₂ h
      rw [h22] at bad
      exact (not_lt_of_ge hs12 bad).elim
  have hvXR : D-F.X v₁ = D-F.X v₂ := by
    rcases lt_trichotomy (D-F.X v₁) (D-F.X v₂) with h|h|h
    · have bad := F.closedGroupB_gap_strict hD hu₁ hv₁ hv₂ h
      rw [h11] at bad
      exact (not_lt_of_ge hs12 bad).elim
    · exact h
    · have bad := F.closedGroupB_gap_strict hD hu₂ hv₂ hv₁ h
      rw [h22] at bad
      exact (not_lt_of_ge hs21 bad).elim
  have hvX : F.X v₁ = F.X v₂ := by linarith only [hvXR]
  obtain ⟨_,hyu₁,hcu₁⟩ := F.closedGroupA_shape hD hu₁
  obtain ⟨_,hyu₂,hcu₂⟩ := F.closedGroupA_shape hD hu₂
  obtain ⟨_,hyv₁,hcv₁⟩ := F.closedGroupB_shape hD hv₁
  obtain ⟨_,hyv₂,hcv₂⟩ := F.closedGroupB_shape hD hv₂
  exact ⟨F.closed_of_coords_eq huX (closed_circle_y_unique huX hyu₁ hyu₂ hcu₁ hcu₂),
    F.closed_of_coords_eq hvX (closed_circle_y_unique hvXR hyv₁ hyv₂ hcv₁ hcv₂)⟩

end AxisFrame
end BlueP132BFrame
/- P132 B: combine shell extremes, one common strict side, all cross upper
   bounds and closed midpoint monotonicity. The triangle overlap is allowed.
   Offline Lean draft, append after the named dependent notes. -/
namespace BlueP132BFrame

theorem axisDet_reverse (a b p : Plane) : axisDet b a p = -axisDet a b p := by
  unfold axisDet
  ring

theorem AxisFrame.reversed_y {a b : Plane} {D σ : ℝ}
    (F : AxisFrame a b D σ) (Fr : AxisFrame b a D (-σ)) (p : Plane) :
    Fr.Y p=F.Y p := by
  rw [Fr.y_spec,F.y_spec,axisDet_reverse]
  ring

end BlueP132BFrame

namespace BlueP132V1Assembly
open BlueP132UniqueD (side)
open BlueP132BFrame (AxisFrame axisDet)

/-- Ordinary shell pairs at one fixed red chord admit at most one blue pair.
    The old anchors can be the same point, and need only be no farther than
    D from the opposite anchor. A genuine blue pair excludes the red anchor
    from either shell automatically. -/
theorem Geometry.two_shells_one_blue
    {A : Finset Plane} {D s t : ℝ} {z a₀ b₀ a b p q : Plane}
    (G : Geometry A D s t z a₀ b₀)
    (ha : a∈A) (hb : b∈A) (hp : p∈A) (hq : q∈A)
    (hab : dist a b=D) (hpD : dist p a=D) (hqD : dist q b=D)
    (hsame : 0<side a b p * side a b q)
    (compat : ∀ w, side a b w=axisDet a b w)
    (hMaxA : ∀ i∈redShell A D a,∀ j∈redShell A D a,dist i j≤dist b p)
    (hMaxB : ∀ i∈redShell A D b,∀ j∈redShell A D b,dist i j≤dist a q)
    {u₁ u₂ v₁ v₂ : Plane}
    (hu₁ : u₁∈A) (hu₂ : u₂∈A) (hv₁ : v₁∈A) (hv₂ : v₂∈A)
    (hu₁D : dist u₁ a=D) (hu₂D : dist u₂ a=D)
    (hv₁D : dist v₁ b=D) (hv₂D : dist v₂ b=D)
    (h11 : dist u₁ v₁=s) (h22 : dist u₂ v₂=s) :
    u₁=u₂ ∧ v₁=v₂ := by
  have hD := positive_radius G.diam_mem
  have hne {u v : Plane} (h : dist u v=D) : u≠v := by
    intro he
    rw [he,dist_self] at h
    exact (ne_of_lt hD) h
  have haB {u v : Plane} (hvD : dist v b=D) (h : dist u v=s) : u≠b := by
    intro he
    rw [he,dist_comm b v,hvD] at h
    exact (ne_of_gt G.blue_lt) h
  have hbA {u v : Plane} (huD : dist u a=D) (h : dist u v=s) : v≠a := by
    intro he
    rw [he,huD] at h
    exact (ne_of_gt G.blue_lt) h
  have hdp : axisDet a b p ≠ 0 := by
    intro H
    rw [compat p,H,zero_mul] at hsame
    exact (lt_irrefl 0) hsame
  let σ : ℝ := if 0<axisDet a b p then 1 else -1
  have hσ : σ=1 ∨ σ=-1 := by
    dsimp only [σ]
    by_cases h : 0<axisDet a b p
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hσr : -σ=1 ∨ -σ=-1 := by
    rcases hσ with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h,neg_neg])
  let F := AxisFrame.makePositive a b p D hD hab
  let Fr := AxisFrame.make b a D (-σ) hD ((dist_comm b a).trans hab) hσr
  have hpY : 0<F.Y p := AxisFrame.positive_chosen a b p D hD hab hdp
  have hYeq (w : Plane) : Fr.Y w=F.Y w :=
    AxisFrame.reversed_y (σ := σ) F Fr w
  have hProd : 0<F.Y p*F.Y q := by
    apply (F.same_side hD hσ p q).mpr
    rw [←compat p,←compat q]
    exact hsame
  have hqY : 0<F.Y q := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpY.le h)) hProd
  have left (u : Plane) (hu : u∈A) (huD : dist u a=D) (hub : u≠b) :
      F.ClosedGroupA u :=
    ⟨huD,G.pair_dist_le_diameter hu hb,
      F.shell_all_on_old_positive_side hD hp hpD
        (G.pair_dist_le_diameter hp hb) hpY hMaxA hu huD hub⟩
  have right (v : Plane) (hv : v∈A) (hvD : dist v b=D) (hva : v≠a) :
      F.ClosedGroupB v := by
    refine ⟨hvD,G.pair_dist_le_diameter hv ha,?_⟩
    rw [←hYeq v]
    exact Fr.shell_all_on_old_positive_side hD hq hqD
      (G.pair_dist_le_diameter hq ha) (by rw [hYeq]; exact hqY) hMaxB hv hvD hva
  have cross (u v : Plane) (hu : u∈A) (hv : v∈A)
      (huG : F.ClosedGroupA u) (hvG : F.ClosedGroupB v)
      (hub : u≠b) (hva : v≠a) : dist u v≤s := by
    apply G.interface_same_side_cross_short ha hb hu hv (hne hab) hab
      (hne huG.1) hub hva (hne hvG.1)
    rw [compat u,compat v]
    exact (F.same_side hD hσ u v).mp (mul_pos huG.2.2 hvG.2.2)
  have hu₁b := haB hv₁D h11
  have hu₂b := haB hv₂D h22
  have hv₁a := hbA hu₁D h11
  have hv₂a := hbA hu₂D h22
  have U₁ := left u₁ hu₁ hu₁D hu₁b
  have U₂ := left u₂ hu₂ hu₂D hu₂b
  have V₁ := right v₁ hv₁ hv₁D hv₁a
  have V₂ := right v₂ hv₂ hv₂D hv₂a
  exact F.one_blue_per_closed_interface hD U₁ U₂ V₁ V₂ h11 h22
    (cross u₁ v₂ hu₁ hv₂ U₁ V₂ hu₁b hv₂a)
    (cross u₂ v₁ hu₂ hv₁ U₂ V₁ hu₂b hv₁a)

/-- The exact canonical ring instance; no bespoke hypotheses about
    pendant labels, noncoincidence of the four leaves, or blue uniqueness. -/
theorem Geometry.ring_interface_zero_one_blue
    {A : Finset Plane} {D s t : ℝ} {z a₀ b₀ : Plane}
    (G : Geometry A D s t z a₀ b₀) {n : ℕ} (hn : 0<n) (hn3 : 3≤n) (hOdd : Odd n)
    {w : Fin n → Plane} (hinj : Function.Injective w)
    (hm : ∀ i,w i∈A) (hr : ∀ i,dist (w i) (w (fnext i))=D)
    (compat : ∀ x, side (ringPoint hn w 0) (ringPoint hn w 1) x =
                   axisDet (ringPoint hn w 0) (ringPoint hn w 1) x)
    {u₁ u₂ v₁ v₂ : Plane}
    (hu₁ : u₁∈A) (hu₂ : u₂∈A) (hv₁ : v₁∈A) (hv₂ : v₂∈A)
    (hu₁D : dist u₁ (ringPoint hn w 0)=D) (hu₂D : dist u₂ (ringPoint hn w 0)=D)
    (hv₁D : dist v₁ (ringPoint hn w 1)=D) (hv₂D : dist v₂ (ringPoint hn w 1)=D)
    (h11 : dist u₁ v₁=s) (h22 : dist u₂ v₂=s) :
    u₁=u₂ ∧ v₁=v₂ := by
  let pt := ringPoint hn w
  have mem (i : ℕ) : pt i∈A := hm _
  have hab : dist (pt 0) (pt 1)=D := ringPoint_red_next hn hr 0 hn
  have hpD : dist (pt (n-1)) (pt 0)=D := by
    have H := ringPoint_red_next hn hr (n-1) (by omega)
    change dist (pt (n-1)) (pt (n-1+1))=D at H
    rw [show n-1+1=n by omega,show pt n=pt 0 from ringPoint_wrap hn w] at H
    exact H
  have hqD : dist (pt 2) (pt 1)=D := by
    rw [dist_comm]
    exact ringPoint_red_next hn hr 1 (by omega)
  obtain ⟨hA,hB⟩ := G.ring_shell_extremes_zero hn hn3 hinj hm hr
  have hSide := old_ring_neighbors_same_side_zero A D (positive_radius G.diam_mem) hn hn3
    hOdd (fun _ hx _ hy => G.pair_dist_le_diameter hx hy) hinj hm hr compat
  exact G.two_shells_one_blue (mem 0) (mem 1) (mem (n-1)) (mem 2)
    hab hpD hqD hSide compat hA hB hu₁ hu₂ hv₁ hv₂ hu₁D hu₂D hv₁D hv₂D h11 h22

end BlueP132V1Assembly
/- P132 B: actual RedRing.leftGroup/rightGroup ... at arbitrary i.
   Append after checked ring rotation, RedRing group definitions, and
   Geometry.ring_interface_zero_one_blue. Offline Lean draft. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side)
open BlueP132BFrame (axisDet)

namespace RedRing
variable {A : Finset Plane} {D : ℝ} (R : RedRing A D)

theorem leftGroup_mem_shell {i : Fin R.n} {u : Plane} (hu : u∈R.leftGroup i) :
    u∈A ∧ dist u (R.v i)=D := by
  change u∈insert (R.v (R.next.symm i)) (R.pendantAt i) at hu
  rcases Finset.mem_insert.mp hu with he|he
  · rw [he]
    exact ⟨R.member _,R.prev_red i⟩
  · have hInc : u∈redIncident A D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
    exact ⟨(Finset.mem_filter.mp hInc).1,(dist_comm _ _).trans (R.pendant_parent_red he)⟩

theorem rightGroup_mem_shell {i : Fin R.n} {u : Plane} (hu : u∈R.rightGroup i) :
    u∈A ∧ dist u (R.v (R.next i))=D := by
  change u∈insert (R.v (R.next (R.next i))) (R.pendantAt (R.next i)) at hu
  rcases Finset.mem_insert.mp hu with he|he
  · rw [he]
    exact ⟨R.member _,(dist_comm _ _).trans (R.next_red (R.next i))⟩
  · have hInc : u∈redIncident A D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
    exact ⟨(Finset.mem_filter.mp hInc).1,(dist_comm _ _).trans (R.pendant_parent_red he)⟩

/-- Direct ordered geometry input for the ring ledger. No prior choice of
    a common arc or side, also at n=3. -/
theorem interface_blue_unique
    {s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (i : Fin R.n) {u₁ u₂ v₁ v₂ : Plane}
    (hu₁ : u₁∈R.leftGroup i) (hu₂ : u₂∈R.leftGroup i)
    (hv₁ : v₁∈R.rightGroup i) (hv₂ : v₂∈R.rightGroup i)
    (h₁ : dist u₁ v₁=s) (h₂ : dist u₂ v₂=s) :
    u₁=u₂ ∧ v₁=v₂ := by
  have hn : 0<R.n := by have h := R.large; omega
  let w (j : Fin R.n) := R.v (ringRotate i j)
  have hI : Function.Injective w := R.distinct.comp (ringRotate_injective i)
  have hM (j : Fin R.n) : w j∈A := R.member _
  have hR (j : Fin R.n) : dist (w j) (w (fnext j))=D := by
    dsimp only [w]
    rw [ringRotate_keeps_fnext]
    exact R.red _
  have h0 : ringPoint hn w 0=R.v i := by
    unfold ringPoint
    dsimp only [w]
    rw [ringRotate_zero i _ (Nat.zero_mod R.n)]
  have h1 : ringPoint hn w 1=R.v (R.next i) := by
    unfold ringPoint
    dsimp only [w]
    have hm : 1%R.n=1 := Nat.mod_eq_of_lt (by have h := R.large; omega)
    rw [ringRotate_one i _ hm,R.next_apply]
  obtain ⟨hu₁A,hu₁D⟩ := R.leftGroup_mem_shell hu₁
  obtain ⟨hu₂A,hu₂D⟩ := R.leftGroup_mem_shell hu₂
  obtain ⟨hv₁A,hv₁D⟩ := R.rightGroup_mem_shell hv₁
  obtain ⟨hv₂A,hv₂D⟩ := R.rightGroup_mem_shell hv₂
  exact G.ring_interface_zero_one_blue hn R.large R.odd hI hM hR (fun _ => rfl)
    hu₁A hu₂A hv₁A hv₂A
    (by rw [h0]; exact hu₁D) (by rw [h0]; exact hu₂D)
    (by rw [h1]; exact hv₁D) (by rw [h1]; exact hv₂D) h₁ h₂

noncomputable def orientedBlueAt (s : ℝ) (i : Fin R.n) : Finset (Plane × Plane) :=
  ((R.leftGroup i).product (R.rightGroup i)).filter (fun uv => dist uv.1 uv.2=s)

/-- Cardinal formulation for a ledger whose interface bins use this
    orientation. For unordered edges, map/quotient the same bin and its
    cardinal is no larger. -/
theorem orientedBlueAt_card_le_one
    {s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (i : Fin R.n) : (R.orientedBlueAt s i).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  change x∈((R.leftGroup i).product (R.rightGroup i)).filter _ at hx
  change y∈((R.leftGroup i).product (R.rightGroup i)).filter _ at hy
  obtain ⟨hxLR,hxB⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyLR,hyB⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxl,hxr⟩ := Finset.mem_product.mp hxLR
  obtain ⟨hyl,hyr⟩ := Finset.mem_product.mp hyLR
  obtain ⟨hl,hr⟩ := R.interface_blue_unique G i hxl hyl hxr hyr hxB hyB
  exact Prod.ext hl hr

end RedRing
end BlueP132V1Assembly

/- Canonical side signs needed by type 2. Ring indices increase modulo n,
   but every comparison uses an ordinary non-wrapping interval disjoint
   from the chosen diameter edge. -/
namespace BlueP132V1Assembly
open scoped Classical
open BlueP132UniqueD (side Opposite diam_pair_strict_sides)

private def SameStrictSide (a b p q : Plane) : Prop :=
  (0<side a b p ∧ 0<side a b q) ∨ (side a b p<0 ∧ side a b q<0)

private theorem opposite_reverse_type2 {a b p q : Plane}
    (h : Opposite a b p q) : Opposite a b q p := by
  rcases h with h|h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

private theorem opposite_first_nonzero_type2 {a b p q : Plane}
    (h : Opposite a b p q) : side a b p≠0 := by
  rcases h with h|h
  · exact ne_of_gt h.1
  · exact ne_of_lt h.1

private theorem same_then_flip_type2 {a b p q r : Plane}
    (hp : SameStrictSide a b p q) (hq : Opposite a b q r) :
    Opposite a b p r := by
  rcases hp with ⟨hp,hq₁⟩|⟨hp,hq₁⟩ <;> rcases hq with ⟨hq₂,hr⟩|⟨hq₂,hr⟩
  · exact Or.inl ⟨hp,hr⟩
  · exact ((not_lt_of_ge hq₂.le) hq₁).elim
  · exact ((not_lt_of_ge hq₁.le) hq₂).elim
  · exact Or.inr ⟨hp,hr⟩

private theorem two_flips_same_type2 {a b p q r : Plane}
    (hp : Opposite a b p q) (hq : Opposite a b q r) :
    SameStrictSide a b p r := by
  rcases hp with ⟨hp,hq₁⟩|⟨hp,hq₁⟩ <;> rcases hq with ⟨hq₂,hr⟩|⟨hq₂,hr⟩
  · exact ((not_lt_of_ge hq₁.le) hq₂).elim
  · exact Or.inl ⟨hp,hr⟩
  · exact Or.inr ⟨hp,hr⟩
  · exact ((not_lt_of_ge hq₂.le) hq₁).elim

private theorem exact_red_path_sides_type2
    (a b : Plane) (w : ℕ → Plane) (len : ℕ)
    (flip : ∀ i<len, Opposite a b (w i) (w (i+1)))
    (hbase : 0<len ∨ side a b (w 0)≠0) :
    if len%2=0 then SameStrictSide a b (w 0) (w len)
    else Opposite a b (w 0) (w len) := by
  have h0 : side a b (w 0)≠0 := hbase.elim
    (fun h => opposite_first_nonzero_type2 (flip 0 h)) id
  have H : ∀ i≤len,
      if i%2=0 then SameStrictSide a b (w 0) (w i)
      else Opposite a b (w 0) (w i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [if_pos (by decide : 0 % 2 = 0)]
      rcases lt_or_gt_of_ne h0 with h|h
      · exact Or.inr ⟨h,h⟩
      · exact Or.inl ⟨h,h⟩
    | succ i ih =>
      intro hi
      have hf := flip i (by omega)
      have hp := ih (by omega)
      by_cases he : i%2=0
      · have ho : i.succ%2≠0 := by omega
        rw [if_pos he] at hp
        rw [if_neg ho]
        exact same_then_flip_type2 hp hf
      · have ho : i.succ%2=0 := by omega
        rw [if_neg he] at hp
        rw [if_pos ho]
        exact two_flips_same_type2 hp hf
  exact H len le_rfl

/-- Range version of the exact sign table, including zero-length paths
    whenever the unique endpoint is off the comparison line. -/
private theorem Geometry.ring_linear_interval_sign_type2
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn : 0<n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    (u w l r : ℕ) (hu : u<n) (hw : w<n) (huw : u≠w) (hr : r<n) (hlr : l≤r)
    (hcut : dist (ringPoint hn v u) (ringPoint hn v w)=D)
    (havoid : ∀ j,l≤j → j≤r → j≠u ∧ j≠w)
    (hbase : l<r ∨ side (ringPoint hn v u) (ringPoint hn v w) (ringPoint hn v l)≠0) :
    if (r-l)%2=0 then
      SameStrictSide (ringPoint hn v u) (ringPoint hn v w) (ringPoint hn v l) (ringPoint hn v r)
    else Opposite (ringPoint hn v u) (ringPoint hn v w) (ringPoint hn v l) (ringPoint hn v r) := by
  let pt := ringPoint hn v
  let walk (j : ℕ) := pt (l+j)
  have memb (j : ℕ) : pt j∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have flip (j : ℕ) (hj : j<r-l) :
      Opposite (pt u) (pt w) (walk j) (walk (j+1)) := by
    have h₀ := havoid (l+j) (by omega) (by omega)
    have h₁ := havoid (l+(j+1)) (by omega) (by omega)
    have hstep : dist (walk j) (walk (j+1))=D := by
      simpa only [walk,Nat.add_assoc] using ringPoint_red_next hn hred (l+j) (by omega)
    exact diam_pair_strict_sides (pt u) (pt w) (walk j) (walk (j+1)) D
      (distinct hu hw huw) (distinct (by omega) hu h₀.1) (distinct (by omega) hw h₀.2)
      (distinct (by omega) hu h₁.1) (distinct (by omega) hw h₁.2) hcut hstep
      (G.pair_dist_le_diameter (memb _) (memb u))
      (G.pair_dist_le_diameter (memb _) (memb w))
      (G.pair_dist_le_diameter (memb _) (memb u))
      (G.pair_dist_le_diameter (memb _) (memb w))
  have hwalk0 : walk 0=pt l := by simp [walk]
  have hwalkR : walk (r-l)=pt r := by
    dsimp only [walk]
    rw [show l+(r-l)=r by omega]
  have hinit : 0<r-l ∨ side (pt u) (pt w) (walk 0)≠0 := by
    rw [hwalk0]
    exact hbase.elim (fun h => Or.inl (by omega)) Or.inr
  have h := exact_red_path_sides_type2 (pt u) (pt w) walk (r-l) flip hinit
  rwa [hwalk0,hwalkR] at h

/-- Both orientations for a type-2 active center and its possible ring
    blue endpoint. The relative signs of r and the other red neighbor
    follow from the odd complementary interval length n-4. -/
theorem Geometry.type2_ring_step_sides
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn5 : 5≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D) :
    let pt := ringPoint (by omega : 0<n) v
    Opposite (pt 0) (pt 1) (pt 3) (pt (n-1)) ∧
    Opposite (pt 0) (pt (n-1)) (pt (n-3)) (pt 1) := by
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  change Opposite (pt 0) (pt 1) (pt 3) (pt (n-1)) ∧
    Opposite (pt 0) (pt (n-1)) (pt (n-3)) (pt 1)
  have h01 : dist (pt 0) (pt 1)=D := ringPoint_red_next hn hred 0 hn
  have h0R : dist (pt 0) (pt (n-1))=D := by
    have h := ringPoint_red_next hn hred (n-1) (by omega)
    change dist (pt (n-1)) (pt (n-1+1))=D at h
    rw [show n-1+1=n by omega,show pt n=pt 0 from ringPoint_wrap hn v] at h
    rw [dist_comm]
    exact h
  have hmod : n%2=1 := by obtain ⟨k,hk⟩ := hOdd; omega
  have H₁ := G.ring_linear_interval_sign_type2 hn hinj hmem hred 0 1 3 (n-1)
    hn (by omega) (by omega) (by omega) (by omega) h01
    (fun k hk hK => ⟨by omega,by omega⟩) (Or.inl (by omega))
  have H₂ := G.ring_linear_interval_sign_type2 hn hinj hmem hred 0 (n-1) 1 (n-3)
    hn (by omega) (by omega) (by omega) (by omega) h0R
    (fun k hk hK => ⟨by omega,by omega⟩) (Or.inl (by omega))
  rw [if_neg (show (n-1-3)%2≠0 by omega)] at H₁
  rw [if_neg (show (n-3-1)%2≠0 by omega)] at H₂
  exact ⟨H₁,opposite_reverse_type2 H₂⟩

/-- Both orientations for an exterior pendant whose ring parent is at
    step 2 from the active center. The complementary interval has even
    length n-3, so parent and unused red neighbor have the same strict side.
    The red leaf edge flips that side. This includes the triangle n=3. -/
theorem Geometry.type2_pendant_step_sides
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane}
    (G : Geometry A D s t z a b) {n : ℕ} (hn3 : 3≤n) (hOdd : Odd n)
    {v : Fin n → Plane} (hinj : Function.Injective v) (hmem : ∀ i,v i∈A)
    (hred : ∀ i,dist (v i) (v (fnext i))=D)
    {r : Plane} (hr : r∈A) (hroff : ∀ i,r≠v i) :
    let pt := ringPoint (by omega : 0<n) v
    (dist (pt 2) r=D → Opposite (pt 0) (pt 1) r (pt (n-1))) ∧
    (dist (pt (n-2)) r=D → Opposite (pt 0) (pt (n-1)) r (pt 1)) := by
  have hn : 0<n := by omega
  let pt := ringPoint hn v
  change (dist (pt 2) r=D → Opposite (pt 0) (pt 1) r (pt (n-1))) ∧
    (dist (pt (n-2)) r=D → Opposite (pt 0) (pt (n-1)) r (pt 1))
  have h01 : dist (pt 0) (pt 1)=D := ringPoint_red_next hn hred 0 hn
  have h0R : dist (pt 0) (pt (n-1))=D := by
    have h := ringPoint_red_next hn hred (n-1) (by omega)
    change dist (pt (n-1)) (pt (n-1+1))=D at h
    rw [show n-1+1=n by omega,show pt n=pt 0 from ringPoint_wrap hn v] at h
    rw [dist_comm]
    exact h
  have hmod : n%2=1 := by obtain ⟨k,hk⟩ := hOdd; omega
  have memb (k : ℕ) : pt k∈A := hmem _
  have distinct {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) : pt i≠pt j :=
    ringPoint_inj_in_range hn hinj hi hj hne
  have leafFlip (w p : ℕ) (hw : w<n) (hw0 : w≠0) (hp : p<n) (hp0 : p≠0)
      (hpw : p≠w) (hcut : dist (pt 0) (pt w)=D) (hpr : dist (pt p) r=D) :
      Opposite (pt 0) (pt w) (pt p) r :=
    diam_pair_strict_sides (pt 0) (pt w) (pt p) r D
      (distinct hn hw (Ne.symm hw0)) (distinct hp hn hp0) (distinct hp hw hpw)
      (hroff _) (hroff _) hcut hpr
      (G.pair_dist_le_diameter (memb p) (memb 0)) (G.pair_dist_le_diameter (memb p) (memb w))
      (G.pair_dist_le_diameter hr (memb 0)) (G.pair_dist_le_diameter hr (memb w))
  constructor
  · intro hp
    have hf := leafFlip 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) h01 hp
    have H := G.ring_linear_interval_sign_type2 hn hinj hmem hred 0 1 2 (n-1)
      hn (by omega) (by omega) (by omega) (by omega) h01
      (fun k hk hK => ⟨by omega,by omega⟩) (Or.inr (opposite_first_nonzero_type2 hf))
    rw [if_pos (show (n-1-2)%2=0 by omega)] at H
    have Hrev : SameStrictSide (pt 0) (pt 1) (pt (n-1)) (pt 2) := by
      rcases H with h|h
      · exact Or.inl ⟨h.2,h.1⟩
      · exact Or.inr ⟨h.2,h.1⟩
    exact opposite_reverse_type2 (same_then_flip_type2 Hrev hf)
  · intro hp
    have hf := leafFlip (n-1) (n-2) (by omega) (by omega) (by omega) (by omega) (by omega) h0R hp
    have hbase : 1<n-2 ∨ side (pt 0) (pt (n-1)) (pt 1)≠0 := by
      by_cases h : 1<n-2
      · exact Or.inl h
      · right
        have he : n-2=1 := by omega
        simpa only [he] using opposite_first_nonzero_type2 hf
    have H := G.ring_linear_interval_sign_type2 hn hinj hmem hred 0 (n-1) 1 (n-2)
      hn (by omega) (by omega) (by omega) (by omega) h0R
      (fun k hk hK => ⟨by omega,by omega⟩) hbase
    rw [if_pos (show (n-2-1)%2=0 by omega)] at H
    exact opposite_reverse_type2 (same_then_flip_type2 H hf)

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.type2_ring_step_sides
#print axioms BlueP132V1Assembly.Geometry.type2_pendant_step_sides
namespace BlueP132V1Assembly

namespace RedRing
variable {A : Finset Plane} {D : ℝ} (R : RedRing A D)

theorem rotate_zero_at (i : Fin R.n) :
    ringRotate i (⟨0,by have h := R.large; omega⟩ : Fin R.n)=i :=
  ringRotate_zero i _ rfl

theorem rotate_one_at (i : Fin R.n) :
    ringRotate i (⟨1,by have h := R.large; omega⟩ : Fin R.n)=R.next i := by
  rw [R.next_apply]
  exact ringRotate_one i _ rfl

theorem rotate_two_at (i : Fin R.n) :
    ringRotate i (⟨2,by have h := R.large; omega⟩ : Fin R.n)=R.next (R.next i) := by
  rw [R.next_apply,R.next_apply]
  exact ringRotate_two i _ rfl

theorem rotate_three_at (i : Fin R.n) (hn4 : 4≤R.n) :
    ringRotate i (⟨3,by omega⟩ : Fin R.n)=R.next (R.next (R.next i)) := by
  rw [R.next_apply,R.next_apply,R.next_apply]
  exact ringRotate_three i _ rfl

theorem rotate_back_one_at (i : Fin R.n) :
    ringRotate i (⟨R.n-1,by have h := R.large; omega⟩ : Fin R.n)=R.next.symm i := by
  let m := R.next.symm i
  let d : Fin R.n := ⟨1,by have h := R.large; omega⟩
  have he : ringRotate m d=i := (R.rotate_one_at m).trans (R.next.apply_symm_apply i)
  have h := ringRotate_complement m d (by decide : 0<(1:ℕ))
  simpa only [he,d,m] using h

theorem rotate_back_two_at (i : Fin R.n) :
    ringRotate i (⟨R.n-2,by have h := R.large; omega⟩ : Fin R.n)=R.next.symm (R.next.symm i) := by
  let m := R.next.symm (R.next.symm i)
  let d : Fin R.n := ⟨2,by have h := R.large; omega⟩
  have he : ringRotate m d=i := by
    rw [show ringRotate m d=R.next (R.next m) from R.rotate_two_at m]
    simp [m]
  have h := ringRotate_complement m d (by decide : 0<(2:ℕ))
  simpa only [he,d,m] using h

theorem rotate_back_three_at (i : Fin R.n) (hn4 : 4≤R.n) :
    ringRotate i (⟨R.n-3,by omega⟩ : Fin R.n)=R.next.symm (R.next.symm (R.next.symm i)) := by
  let m := R.next.symm (R.next.symm (R.next.symm i))
  let d : Fin R.n := ⟨3,by omega⟩
  have he : ringRotate m d=i := by
    rw [show ringRotate m d=R.next (R.next (R.next m)) from R.rotate_three_at m hn4]
    simp [m]
  have h := ringRotate_complement m d (by decide : 0<(3:ℕ))
  simpa only [he,d,m] using h

theorem next_three_eq_self_three (hn : R.n=3) (i : Fin R.n) :
    R.next (R.next (R.next i))=i := by
  have h (n : ℕ) (hn : n=3) (i : Fin n) : fnext (fnext (fnext i))=i := by
    subst n
    fin_cases i <;> rfl
  simpa only [R.next_apply] using h R.n hn i

/-- The same red cyclic ordering, based at an arbitrary vertex. -/
def shifted (i : Fin R.n) : RedRing A D where
  n := R.n
  large := R.large
  odd := R.odd
  v := fun k => R.v (ringRotate i k)
  distinct := R.distinct.comp (ringRotate_injective i)
  member := fun _ => R.member _
  red := fun k => by
    rw [ringRotate_keeps_fnext]
    exact R.red _

theorem shifted_atVal (i : Fin R.n) (j : ℕ) (hj : j<R.n) :
    ringPoint (n:=R.n) (by have h := R.large; omega) (R.shifted i).v j =
      R.v (ringRotate i ⟨j,hj⟩) := by
  unfold ringPoint
  change R.v (ringRotate i ⟨j%R.n,_⟩)=R.v (ringRotate i ⟨j,hj⟩)
  have he : (⟨j%R.n,Nat.mod_lt _ (by have h := R.large; omega)⟩ : Fin R.n) = ⟨j,hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hj)
  exact congrArg (fun k => R.v (ringRotate i k)) he

end RedRing
end BlueP132V1Assembly
namespace BlueP132V1Assembly
open BlueP132UniqueD (Opposite)

private theorem opposite_symm_local {a b u v : Plane} (h : Opposite a b u v) :
    Opposite a b v u := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · exact Or.inl ⟨h₂,h₁⟩

theorem Geometry.active_center_no_forward_three
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (R : RedRing A D) (i : Fin R.n) (hi : i ∈ ringActive R s) :
    dist (R.v (R.next (R.next (R.next i)))) (R.v i) ≠ s := by
  intro hb
  have hn := R.large
  have hodd := R.odd
  have hn5 : 5 ≤ R.n := by
    by_contra! h
    have ho := hodd
    obtain ⟨k,hk⟩ := ho
    have hn3 : R.n=3 := by omega
    rw [R.next_three_eq_self_three hn3 i,dist_self] at hb
    exact (positive_radius G.blue_mem).ne' hb.symm
  have h := (G.type2_ring_step_sides (v:=(R.shifted i).v) hn5 (R.shifted i).odd (R.shifted i).distinct (R.shifted i).member (R.shifted i).red).1
  have h₀ := (R.shifted_atVal i 0 (by omega)).trans (congrArg R.v (R.rotate_zero_at i))
  have h₁ := (R.shifted_atVal i 1 (by omega)).trans (congrArg R.v (R.rotate_one_at i))
  have h₃ := (R.shifted_atVal i 3 (by omega)).trans (congrArg R.v (R.rotate_three_at i (by omega)))
  have hM := (R.shifted_atVal i (R.n-1) (by omega)).trans (congrArg R.v (R.rotate_back_one_at i))
  change Opposite (ringPoint (n:=R.n) _ (R.shifted i).v 0) (ringPoint (n:=R.n) _ (R.shifted i).v 1) (ringPoint (n:=R.n) _ (R.shifted i).v 3)
    (ringPoint (n:=R.n) _ (R.shifted i).v (R.n-1)) at h
  rw [h₀,h₁,h₃,hM] at h
  exact G.active_center_opposite_forbids_blue R i hi (R.member _) hb
    (Or.inr (opposite_symm_local h))

theorem Geometry.active_center_no_backward_three
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (R : RedRing A D) (i : Fin R.n) (hi : i ∈ ringActive R s) :
    dist (R.v (R.next.symm (R.next.symm (R.next.symm i)))) (R.v i) ≠ s := by
  intro hb
  have hn := R.large
  have hodd := R.odd
  have hn5 : 5 ≤ R.n := by
    by_contra! h
    have ho := hodd
    obtain ⟨k,hk⟩ := ho
    have hn3 : R.n=3 := by omega
    have he := R.next_three_eq_self_three hn3 (R.next.symm (R.next.symm (R.next.symm i)))
    simp only [R.next.apply_symm_apply] at he
    rw [←he,dist_self] at hb
    exact (positive_radius G.blue_mem).ne' hb.symm
  have h := (G.type2_ring_step_sides (v:=(R.shifted i).v) hn5 (R.shifted i).odd (R.shifted i).distinct (R.shifted i).member (R.shifted i).red).2
  have h₀ := (R.shifted_atVal i 0 (by omega)).trans (congrArg R.v (R.rotate_zero_at i))
  have h₁ := (R.shifted_atVal i 1 (by omega)).trans (congrArg R.v (R.rotate_one_at i))
  have h₃ := (R.shifted_atVal i (R.n-3) (by omega)).trans
    (congrArg R.v (R.rotate_back_three_at i (by omega)))
  have hM := (R.shifted_atVal i (R.n-1) (by omega)).trans (congrArg R.v (R.rotate_back_one_at i))
  change Opposite (ringPoint (n:=R.n) _ (R.shifted i).v 0) (ringPoint (n:=R.n) _ (R.shifted i).v (R.n-1))
    (ringPoint (n:=R.n) _ (R.shifted i).v (R.n-3)) (ringPoint (n:=R.n) _ (R.shifted i).v 1) at h
  rw [h₀,hM,h₃,h₁] at h
  exact G.active_center_opposite_forbids_blue R i hi (R.member _) hb
    (Or.inl (opposite_symm_local h))

theorem Geometry.active_center_no_pendant_backward_two
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    (R : RedRing A D) (i : Fin R.n) (hi : i ∈ ringActive R s)
    (hp : p ∈ R.pendantAt (R.next.symm (R.next.symm i))) :
    dist p (R.v i) ≠ s := by
  intro hb
  have hn := R.large
  have hpA : p∈A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
  have hOff (j : Fin R.n) : p≠(R.shifted i).v j := R.pendant_off_ring hp _
  have h := (G.type2_pendant_step_sides (v:=(R.shifted i).v) hn (R.shifted i).odd (R.shifted i).distinct (R.shifted i).member (R.shifted i).red hpA hOff).2
  have h₀ := (R.shifted_atVal i 0 (by omega)).trans (congrArg R.v (R.rotate_zero_at i))
  have h₁ := (R.shifted_atVal i 1 (by omega)).trans (congrArg R.v (R.rotate_one_at i))
  have h₂ := (R.shifted_atVal i (R.n-2) (by omega)).trans (congrArg R.v (R.rotate_back_two_at i))
  have hM := (R.shifted_atVal i (R.n-1) (by omega)).trans (congrArg R.v (R.rotate_back_one_at i))
  change (dist (ringPoint (n:=R.n) _ (R.shifted i).v (R.n-2)) p = D →
    Opposite (ringPoint (n:=R.n) _ (R.shifted i).v 0) (ringPoint (n:=R.n) _ (R.shifted i).v (R.n-1)) p (ringPoint (n:=R.n) _ (R.shifted i).v 1)) at h
  rw [h₀,hM,h₂,h₁] at h
  exact G.active_center_opposite_forbids_blue R i hi hpA hb
    (Or.inl (opposite_symm_local (h (R.pendant_parent_red hp))))

theorem Geometry.bare_interface_blue_not_blocked
    {A : Finset Plane} {D s t : ℝ} {z a b : Plane} (G : Geometry A D s t z a b)
    (R : RedRing A D) (i : Fin R.n)
    (hi : R.next.symm i ∈ ringActive R s ∨ R.next (R.next i) ∈ ringActive R s) :
    dist (R.v (R.next.symm i)) (R.v (R.next (R.next i))) ≠ s := by
  intro hb
  rcases hi with h | h
  · apply G.active_center_no_forward_three R (R.next.symm i) h
    rw [R.next.apply_symm_apply,dist_comm]
    exact hb
  · apply G.active_center_no_backward_three R (R.next (R.next i)) h
    simp only [R.next.symm_apply_apply]
    exact hb

theorem Geometry.pendant_interface_right_not_active
    {A : Finset Plane} {D s t : ℝ} {z a b p : Plane} (G : Geometry A D s t z a b)
    (R : RedRing A D) (i : Fin R.n) (hp : p∈R.pendantAt i)
    (h : dist p (R.v (R.next (R.next i)))=s) : R.next (R.next i)∉ringActive R s := by
  intro he
  have hh : p ∈ R.pendantAt (R.next.symm (R.next.symm (R.next (R.next i)))) := by
    simpa only [R.next.symm_apply_apply] using hp
  exact (G.active_center_no_pendant_backward_two R (R.next (R.next i)) he hh) h

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.Geometry.bare_interface_blue_not_blocked
#print axioms BlueP132V1Assembly.Geometry.pendant_interface_right_not_active
namespace BlueP132V1Assembly
open scoped Classical

theorem geometry_odd_ring_count : OddRingBound := by
  intro A D s t z a b G h
  obtain ⟨n,hn,hodd,v,hinj,hmem,hred⟩ := h
  let R : RedRing A D := ⟨n,hn,hodd,v,hinj,hmem,hred⟩
  apply G.odd_ring_count_given_local_interfaces R
  · intro i u hu w hw u' hu' w' hw' h₁ h₂
    exact R.interface_blue_unique G i hu hu' hw hw' h₁ h₂
  · intro i hi
    exact G.bare_interface_blue_not_blocked R i hi
  · intro i p hp hBlue
    exact G.pendant_interface_right_not_active R i hp hBlue

/-- Full proof for the v1 frozen P132 interior-edge-budget statement. -/
theorem p132_interior_edge_budget_v1 :
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card →
      let R := A.offDiag.image (fun p => dist p.1 p.2)
      ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
      (∀ d ∈ R, d < D → 2*A.card < (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) →
      ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
      ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
      D+t < 2*s → D^2 ≤ 2*t^2 →
      ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
      (∀ p ∈ A, dist p z ≤ t) →
      let I := A.filter (fun p => dist p z < t)
      let B := A.filter (fun p => dist p z = t)
      ((I.product I).filter (fun p => dist p.1 p.2 = s)).card + 4 ≤ 2*B.card) :=
  dispose_frozen_from_geometry_counts geometry_odd_ring_count geometry_no_odd_ring_count

end BlueP132V1Assembly

#print axioms BlueP132V1Assembly.geometry_odd_ring_count
#print axioms BlueP132V1Assembly.p132_interior_edge_budget_v1
