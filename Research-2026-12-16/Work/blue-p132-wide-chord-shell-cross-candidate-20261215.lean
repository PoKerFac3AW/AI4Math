import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BlueP132WideChord

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def sd (px py qx qy : R) : R := (px-qx)^2+(py-qy)^2

theorem four_equal_sides_diagonal_sq (px py qx qy rx ry wx wy S : R)
    (hPQ : sd px py qx qy = S^2) (hQR : sd qx qy rx ry = S^2)
    (hRW : sd rx ry wx wy = S^2) (hWP : sd wx wy px py = S^2)
    (hPR : 0 < sd px py rx ry) (hQW : 0 < sd qx qy wx wy) :
    sd px py rx ry + sd qx qy wx wy = 4*S^2 := by
  unfold sd at *
  let dx := rx-px
  let dy := ry-py
  let ax := 2*qx-px-rx
  let ay := 2*qy-py-ry
  let bx := 2*wx-px-rx
  let by0 := 2*wy-py-ry
  have hA : dx*ax+dy*ay=0 := by
    dsimp [dx,dy,ax,ay]
    linear_combination hPQ-hQR
  have hB : dx*bx+dy*by0=0 := by
    dsimp [dx,dy,bx,by0]
    linear_combination hWP-hRW
  have hCross : ax*by0-ay*bx=0 := by
    by_cases hdx : dx=0
    · have hdy : dy≠0 := by
        intro hz
        dsimp [dx] at hdx
        dsimp [dy] at hz
        have hrx : px=rx := by linarith
        have hry : py=ry := by linarith
        rw [hrx,hry] at hPR
        norm_num at hPR
      have hzero : dy*(ax*by0-ay*bx)=0 := by linear_combination ax*hB-bx*hA
      exact (mul_eq_zero.mp hzero).resolve_left hdy
    · have hzero : dx*(ax*by0-ay*bx)=0 := by linear_combination by0*hA-ay*hB
      exact (mul_eq_zero.mp hzero).resolve_left hdx
  have hN : ax^2+ay^2=bx^2+by0^2 := by
    dsimp [ax,ay,bx,by0]
    linear_combination 2*hPQ+2*hQR-2*hWP-2*hRW
  have hprod : ((ax-bx)^2+(ay-by0)^2)*((ax+bx)^2+(ay+by0)^2)=0 := by
    calc
      _ = (ax^2+ay^2-(bx^2+by0^2))^2+4*(ax*by0-ay*bx)^2 := by ring
      _ = 0 := by rw [hN,hCross]; ring
  have hsep : 0 < (ax-bx)^2+(ay-by0)^2 := by
    calc
      0 < 4*((qx-wx)^2+(qy-wy)^2) := mul_pos (by norm_num) hQW
      _ = (ax-bx)^2+(ay-by0)^2 := by dsimp [ax,ay,bx,by0]; ring
  have hSum := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hsep)
  have hax : ax+bx=0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    exact (not_lt_of_ge (le_of_eq hSum)) (add_pos_of_pos_of_nonneg hp (sq_nonneg _))
  have hay : ay+by0=0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    exact (not_lt_of_ge (le_of_eq hSum)) (add_pos_of_nonneg_of_pos (sq_nonneg _) hp)
  have hMx : px+rx-qx-wx=0 := by dsimp [ax,bx] at hax; linarith
  have hMy : py+ry-qy-wy=0 := by dsimp [ay,by0] at hay; linarith
  let L := (px-rx)^2+(py-ry)^2+((qx-wx)^2+(qy-wy)^2)
  have hE : L+(px+rx-qx-wx)^2+(py+ry-qy-wy)^2=4*S^2 := by
    dsimp [L]
    linear_combination hPQ+hQR+hRW+hWP
  rw [hMx,hMy] at hE
  simpa [L] using hE

theorem wide_no_equal_C4_xy (px py qx qy rx ry wx wy S D : R)
    (hPQ : sd px py qx qy = S^2) (hQR : sd qx qy rx ry = S^2)
    (hRW : sd rx ry wx wy = S^2) (hWP : sd wx wy px py = S^2)
    (hPR : 0 < sd px py rx ry) (hQW : 0 < sd qx qy wx wy)
    (hPRD : sd px py rx ry ≤ D^2) (hQWD : sd qx qy wx wy ≤ D^2)
    (hWide : D^2 < 2*S^2) : False := by
  have e := four_equal_sides_diagonal_sq px py qx qy rx ry wx wy S hPQ hQR hRW hWP hPR hQW
  linarith

end BlueP132WideChord

namespace BlueP132WideChord

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem coord_sd_eq_dist_sq (p q : Plane) :
    sd (p 0) (p 1) (q 0) (q 1) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [sd, Real.dist_eq]

theorem wide_no_equal_C4_plane (p q r w : Plane) (s D : ℝ)
    (hPQ : dist p q=s) (hQR : dist q r=s) (hRW : dist r w=s) (hWP : dist w p=s)
    (hPR : p≠r) (hQW : q≠w) (hPRD : dist p r≤D) (hQWD : dist q w≤D)
    (hWide : D^2<2*s^2) : False := by
  apply wide_no_equal_C4_xy (p 0) (p 1) (q 0) (q 1) (r 0) (r 1) (w 0) (w 1) s D
  · rw [coord_sd_eq_dist_sq, hPQ]
  · rw [coord_sd_eq_dist_sq, hQR]
  · rw [coord_sd_eq_dist_sq, hRW]
  · rw [coord_sd_eq_dist_sq, hWP]
  · rw [coord_sd_eq_dist_sq]
    exact pow_pos (dist_pos.mpr hPR) 2
  · rw [coord_sd_eq_dist_sq]
    exact pow_pos (dist_pos.mpr hQW) 2
  · rw [coord_sd_eq_dist_sq]
    have hD : 0≤D := le_trans dist_nonneg hPRD
    nlinarith [mul_nonneg (sub_nonneg.mpr hPRD) (add_nonneg hD (dist_nonneg : 0≤dist p r))]
  · rw [coord_sd_eq_dist_sq]
    have hD : 0≤D := le_trans dist_nonneg hQWD
    nlinarith [mul_nonneg (sub_nonneg.mpr hQWD) (add_nonneg hD (dist_nonneg : 0≤dist q w))]
  · exact hWide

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

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem double_contact_reverse_axis (px py yx yy wx wy t s : R)
    (ht : 0<t) (hts : t<s) (hp : norm2 px py≤t^2)
    (hy : norm2 yx yy=t^2) (hw : norm2 wx wy=t^2)
    (hyw : 0≤dot2 yx yy wx wy) (hne : 0<norm2 (yx-wx) (yy-wy))
    (hPY : (px-yx)^2+(py-yy)^2=s^2) (hPW : (px-wx)^2+(py-wy)^2=s^2) :
    let mx := yx+wx
    let my := yy+wy
    let N := norm2 mx my
    let c := dot2 px py mx my
    0<N ∧ c<0 ∧ 0<norm2 px py ∧ N*px=c*mx ∧ N*py=c*my := by
  let mx := yx+wx
  let my := yy+wy
  let N := norm2 mx my
  let c := dot2 px py mx my
  let dx := yx-wx
  let dy := yy-wy
  change 0<N ∧ c<0 ∧ 0<norm2 px py ∧ N*px=c*mx ∧ N*py=c*my
  have hA : dx*px+dy*py=0 := by
    dsimp [dx,dy,norm2] at *
    linear_combination -(1/2:R)*hPY+(1/2:R)*hPW+(1/2:R)*hy-(1/2:R)*hw
  have hB : dx*mx+dy*my=0 := by
    dsimp only [dx,dy,mx,my]
    unfold norm2 at hy hw
    linear_combination hy-hw
  have hdet : px*my-py*mx=0 := by
    by_cases hdx : dx=0
    · have hdy : dy≠0 := by
        intro hdz
        change 0<dx^2+dy^2 at hne
        rw [hdx,hdz] at hne
        norm_num at hne
      have hz : dy*(px*my-py*mx)=0 := by linear_combination px*hB-mx*hA
      exact (mul_eq_zero.mp hz).resolve_left hdy
    · have hz : dx*(px*my-py*mx)=0 := by linear_combination my*hA-py*hB
      exact (mul_eq_zero.mp hz).resolve_left hdx
  have hN : N = 2*t^2+2*dot2 yx yy wx wy := by
    dsimp [N,mx,my,norm2,dot2]
    unfold norm2 at hy hw
    linear_combination hy+hw
  have hN0 : 0<N := by
    have h := pow_pos ht 2
    linarith only [hN,h,hyw]
  have hNle : t^2≤N := by linarith only [hN,hyw,sq_nonneg t]
  have hcx : N*px=c*mx := by
    dsimp only [N,c,norm2,dot2]
    linear_combination my*hdet
  have hcy : N*py=c*my := by
    dsimp only [N,c,norm2,dot2]
    linear_combination -mx*hdet
  have hsq : c^2=N*norm2 px py := by
    dsimp only [N,c,norm2,dot2]
    linear_combination -(px*my-py*mx)*hdet
  have hPN : 0≤norm2 px py := by
    unfold norm2
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : s^2=norm2 px py+t^2-c := by
    dsimp only [norm2,c,dot2,mx,my]
    unfold norm2 at hy hw
    linear_combination -(1/2:R)*hPY-(1/2:R)*hPW+(1/2:R)*hy+(1/2:R)*hw
  have hlt : c<norm2 px py := by
    have hp' : t<s := hts
    have hss : 0<s+t := by linarith only [ht,hp']
    have hs' := mul_pos (sub_pos.mpr hts) hss
    nlinarith only [hs',hsum]
  have hcneg : c<0 := by
    by_contra hn
    have hc0 : 0≤c := le_of_not_gt hn
    have hPpos : 0<norm2 px py+c := by linarith only [hc0,hlt]
    have hpdif := mul_pos (sub_pos.mpr hlt) hPpos
    have hSm := mul_le_mul_of_nonneg_right (le_trans hp hNle) hPN
    nlinarith only [hpdif,hSm,hsq]
  have hp0 : 0<norm2 px py := by
    by_contra hn
    have hzero : norm2 px py=0 := le_antisymm (le_of_not_gt hn) hPN
    have hpos := sq_pos_of_ne_zero (ne_of_lt hcneg)
    rw [hzero,mul_zero] at hsq
    linarith only [hsq,hpos]
  exact ⟨hN0,hcneg,hp0,hcx,hcy⟩

theorem reverse_axis_contact_supports_shell
    (px py mx my ax ay yx yy t s N c : R)
    (hN : 0<N) (hc : c<0) (hp0 : 0<norm2 px py)
    (hcx : N*px=c*mx) (hcy : N*py=c*my)
    (ha : norm2 ax ay=t^2) (hy : norm2 yx yy=t^2)
    (hM : 0≤dot2 mx my ax ay)
    (hPy : (px-yx)^2+(py-yy)^2=s^2)
    (hgap : t^2<(px-ax)^2+(py-ay)^2 → s^2≤(px-ax)^2+(py-ay)^2) :
    dot2 mx my yx yy ≤ dot2 mx my ax ay := by
  have hE (ux uy : R) :
      N*dot2 px py ux uy=c*dot2 mx my ux uy := by
    unfold dot2
    linear_combination ux*hcx+uy*hcy
  have hpL : dot2 px py ax ay≤0 := by
    have hh : c*dot2 mx my ax ay≤0 := mul_nonpos_of_nonpos_of_nonneg hc.le hM
    by_contra hn
    have hp := mul_pos hN (lt_of_not_ge hn)
    linarith only [hE ax ay,hh,hp]
  have haexp : (px-ax)^2+(py-ay)^2=norm2 px py+t^2-2*dot2 px py ax ay := by
    unfold norm2 dot2 at *
    linear_combination ha
  have hyexp : s^2=norm2 px py+t^2-2*dot2 px py yx yy := by
    unfold norm2 dot2 at *
    linear_combination hy-hPy
  have hnear : t^2<(px-ax)^2+(py-ay)^2 := by linarith only [haexp,hp0,hpL]
  have hLa : dot2 px py ax ay≤dot2 px py yx yy := by
    have hfar := hgap hnear
    linarith only [haexp,hyexp,hfar]
  by_contra hn
  have hswap := mul_lt_mul_of_neg_left (lt_of_not_ge hn) hc
  have hle := mul_le_mul_of_nonneg_left hLa hN.le
  linarith only [hE ax ay,hE yx yy,hswap,hle]

end BlueP132WideChord

namespace BlueP132WideChord
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem double_contact_at_diameter_ends
    (px py ax ay bx by0 yx yy wx wy t s : R)
    (ht : 0<t) (hts : t<s) (hp : norm2 px py≤t^2)
    (ha : norm2 ax ay=t^2) (hb : norm2 bx by0=t^2)
    (hy : norm2 yx yy=t^2) (hw : norm2 wx wy=t^2)
    (hc0 : 0≤dot2 ax ay bx by0) (hc1 : dot2 ax ay bx by0<t^2)
    (hya : dot2 ax ay bx by0≤dot2 yx yy ax ay)
    (hyb : dot2 ax ay bx by0≤dot2 yx yy bx by0)
    (hwa : dot2 ax ay bx by0≤dot2 wx wy ax ay)
    (hwb : dot2 ax ay bx by0≤dot2 wx wy bx by0)
    (hyw : 0≤dot2 yx yy wx wy) (hne : 0<norm2 (yx-wx) (yy-wy))
    (hPY : (px-yx)^2+(py-yy)^2=s^2) (hPW : (px-wx)^2+(py-wy)^2=s^2)
    (hgapA : t^2<(px-ax)^2+(py-ay)^2 → s^2≤(px-ax)^2+(py-ay)^2)
    (hgapB : t^2<(px-bx)^2+(py-by0)^2 → s^2≤(px-bx)^2+(py-by0)^2) :
    ((yx=ax ∧ yy=ay) ∨ (yx=bx ∧ yy=by0)) ∧
      ((wx=ax ∧ wy=ay) ∨ (wx=bx ∧ wy=by0)) := by
  let mx := yx+wx
  let my := yy+wy
  let N := norm2 mx my
  let c := dot2 px py mx my
  have hh : 0<N ∧ c<0 ∧ 0<norm2 px py ∧ N*px=c*mx ∧ N*py=c*my :=
    double_contact_reverse_axis px py yx yy wx wy t s ht hts hp hy hw hyw hne hPY hPW
  obtain ⟨hN,hc,hp0,hcx,hcy⟩ := hh
  have adddot (ux uy : R) : dot2 mx my ux uy=dot2 yx yy ux uy+dot2 wx wy ux uy := by
    dsimp [mx,my,dot2]; ring
  have hMa : 0≤dot2 mx my ax ay := by rw [adddot]; linarith only [hc0,hya,hwa]
  have hMb : 0≤dot2 mx my bx by0 := by rw [adddot]; linarith only [hc0,hyb,hwb]
  have upper (ux uy vx vy : R) (hu : norm2 ux uy=t^2) (hv : norm2 vx vy=t^2) :
      dot2 ux uy vx vy≤t^2 := by
    have hh : norm2 (ux-vx) (uy-vy)=2*t^2-2*dot2 ux uy vx vy := by
      unfold norm2 dot2 at *
      linear_combination hu+hv
    have hn : 0≤norm2 (ux-vx) (uy-vy) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [hn,hh]
  have positive (ux uy vx vy : R) (hu : norm2 ux uy=t^2) (huv : 0≤dot2 ux uy vx vy) :
      0<dot2 ux uy ux uy+dot2 ux uy vx vy := by
    have hs : dot2 ux uy ux uy=norm2 ux uy := by unfold dot2 norm2; ring
    rw [hs,hu]
    exact add_pos_of_pos_of_nonneg (pow_pos ht 2) huv
  have comm (ux uy vx vy : R) : dot2 ux uy vx vy=dot2 vx vy ux uy := by unfold dot2; ring
  have minrule (ux uy : R) (hu : norm2 ux uy=t^2) (hm : 0<dot2 mx my ux uy)
      (hpu : (px-ux)^2+(py-uy)^2=s^2)
      (hUa : dot2 ax ay bx by0≤dot2 ux uy ax ay)
      (hUb : dot2 ax ay bx by0≤dot2 ux uy bx by0) :
      (ux=ax ∧ uy=ay) ∨ (ux=bx ∧ uy=by0) := by
    exact shell_positive_functional_min_at_endpoint ax ay bx by0 ux uy t mx my _
      ht hm ha hb hu hc0 hc1 hUa hUb (upper _ _ _ _ hu ha) (upper _ _ _ _ hu hb)
      (reverse_axis_contact_supports_shell px py mx my ax ay ux uy t s N c
        hN hc hp0 hcx hcy ha hu hMa hpu hgapA)
      (reverse_axis_contact_supports_shell px py mx my bx by0 ux uy t s N c
        hN hc hp0 hcx hcy hb hu hMb hpu hgapB) rfl
  constructor
  · refine minrule yx yy hy ?_ hPY hya hyb
    rw [adddot,comm wx wy yx yy]
    exact positive yx yy wx wy hy hyw
  · refine minrule wx wy hw ?_ hPW hwa hwb
    rw [adddot,add_comm,comm yx yy wx wy]
    exact positive wx wy yx yy hw (by simpa only [comm wx wy yx yy] using hyw)
end BlueP132WideChord

namespace BlueP132WideChord

theorem double_contact_at_diameter_ends_plane (z p a b y w : Plane) (t s D : ℝ)
    (ht : 0<t) (hts : t<s) (hsD : s<D) (hwide : D^2≤2*t^2)
    (hp : dist p z≤t) (ha : dist a z=t) (hb : dist b z=t)
    (hy : dist y z=t) (hw : dist w z=t) (hAB : dist a b=D)
    (hYA : dist y a≤D) (hYB : dist y b≤D)
    (hWA : dist w a≤D) (hWB : dist w b≤D)
    (hYW : dist y w≤D) (hne : y≠w)
    (hPY : dist p y=s) (hPW : dist p w=s)
    (hgapA : t<dist p a → s≤dist p a) (hgapB : t<dist p b → s≤dist p b) :
    (y=a ∨ y=b) ∧ (w=a ∨ w=b) := by
  let X (v : Plane) := v 0-z 0
  let Y (v : Plane) := v 1-z 1
  have hs0 : 0≤s := ht.le.trans hts.le
  have hSq {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith only [hx,hxy])
    nlinarith only [hh]
  have hR (v : Plane) : norm2 (X v) (Y v)=dist v z ^ 2 := by
    simpa only [norm2,X,Y,sd] using coord_sd_eq_dist_sq v z
  have hdist (u v : Plane) :
      (X u-X v)^2+(Y u-Y v)^2=dist u v ^ 2 := by
    rw [← coord_sd_eq_dist_sq]
    unfold X Y sd
    ring
  have hdot (u v : Plane) :
      2*dot2 (X u) (Y u) (X v) (Y v) =
        dist u z ^ 2+dist v z ^ 2-dist u v ^ 2 := by
    rw [← hR u,← hR v,← hdist u v]
    unfold dot2 norm2
    ring
  have abdot := hdot a b
  rw [ha,hb,hAB] at abdot
  have hc0 : 0≤dot2 (X a) (Y a) (X b) (Y b) := by linarith only [abdot,hwide]
  have hc1 : dot2 (X a) (Y a) (X b) (Y b)<t^2 := by
    have hd := pow_pos (lt_of_lt_of_le ht (hts.le.trans hsD.le)) 2
    linarith only [abdot,hd]
  have hmdot (u v : Plane) (hu : dist u z=t) (hv : dist v z=t) (hd : dist u v≤D) :
      dot2 (X a) (Y a) (X b) (Y b)≤dot2 (X u) (Y u) (X v) (Y v) := by
    have hx := hdot u v
    rw [hu,hv] at hx
    have hd' := hSq dist_nonneg hd
    linarith only [hx,abdot,hd']
  have hnear (u : Plane) (hg : t<dist p u → s≤dist p u) :
      t^2 < (X p-X u)^2+(Y p-Y u)^2 → s^2≤(X p-X u)^2+(Y p-Y u)^2 := by
    rw [hdist p u]
    intro hh
    apply hSq hs0 (hg ?_)
    by_contra hn
    exact (not_le_of_gt hh) (hSq dist_nonneg (le_of_not_gt hn))
  have hne' : 0<norm2 (X y-X w) (Y y-Y w) := by
    rw [norm2,hdist y w]
    exact pow_pos (dist_pos.mpr hne) 2
  have lift_eq (u v : Plane) (h : X u=X v ∧ Y u=Y v) : u=v := by
    have h0 : u 0=v 0 := by
      have hh := h.1
      change u 0-z 0=v 0-z 0 at hh
      linarith only [hh]
    have h1 : u 1=v 1 := by
      have hh := h.2
      change u 1-z 1=v 1-z 1 at hh
      linarith only [hh]
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hh := double_contact_at_diameter_ends
      (X p) (Y p) (X a) (Y a) (X b) (Y b) (X y) (Y y) (X w) (Y w) t s
      ht hts (by rw [hR]; exact hSq dist_nonneg hp)
      (by rw [hR,ha]) (by rw [hR,hb]) (by rw [hR,hy]) (by rw [hR,hw])
      hc0 hc1 (hmdot y a hy ha hYA) (hmdot y b hy hb hYB)
      (hmdot w a hw ha hWA) (hmdot w b hw hb hWB)
      (hc0.trans (hmdot y w hy hw hYW)) hne'
      (by rw [hdist,hPY]) (by rw [hdist,hPW]) (hnear a hgapA) (hnear b hgapB)
  exact ⟨hh.1.imp (lift_eq y a) (lift_eq y b), hh.2.imp (lift_eq w a) (lift_eq w b)⟩

end BlueP132WideChord


namespace BlueP132WideChord
open scoped BigOperators
open Finset

theorem cross_edge_count {P : Type*} [DecidableEq P]
    (I B : Finset P) (r : P → P → Prop) [∀ p q, Decidable (r p q)] (z : P)
    (hz : z∈I) (hz0 : ∀ b ∈ B, ¬ r z b)
    (h2 : ∀ i∈I, (B.filter (r i)).card≤2)
    (huniq : ∀ i∈I, ∀ j∈I, 1<(B.filter (r i)).card → 1<(B.filter (r j)).card → i=j) :
    ((I ×ˢ B).filter (fun p => r p.1 p.2)).card≤I.card := by
  let E := (I ×ˢ B).filter (fun p => r p.1 p.2)
  let d (i : P) := (B.filter (r i)).card
  have hd (i : P) (hi : i∈I) : (E.filter (fun p => p.1=i)).card=d i := by
    change (E.filter (fun p => p.1=i)).card=(B.filter (r i)).card
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hE,hpi⟩
      rcases Finset.mem_filter.mp hE with ⟨hIB,hR⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hIB).2,hpi ▸ hR⟩
    · intro p hp q hq hpq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
    · intro b hb
      have hh := Finset.mem_filter.mp hb
      exact ⟨(i,b),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi,hh.1⟩,hh.2⟩,rfl⟩,rfl⟩
  have hsum : E.card=∑ i∈I, d i := by
    rw [Finset.card_eq_sum_card_fiberwise (t := I) (f := Prod.fst)
      (fun _ hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    exact Finset.sum_congr rfl hd
  have hd0 : d z=0 := by
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      (fun b hb => (hz0 b (Finset.mem_filter.mp hb).1) (Finset.mem_filter.mp hb).2))
  change E.card≤I.card
  rw [hsum]
  by_cases he : ∃ i∈I, 1<d i
  · obtain ⟨q,hq,hq1⟩ := he
    have hqz : q≠z := by
      intro hh
      subst q
      omega
    have hz' : z∈I.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqz,hz⟩
    have hc1 := Finset.sum_erase_add I d hq
    have hc2 := Finset.sum_erase_add (I.erase q) d hz'
    have hc3 : (∑ i∈(I.erase q).erase z, d i) ≤ ((I.erase q).erase z).card := by
      calc
        _ ≤ ∑ _i∈(I.erase q).erase z, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hh := Finset.mem_erase.mp (Finset.mem_erase.mp hi).2
          by_contra hn
          exact hh.1 (huniq i hh.2 q hq (lt_of_not_ge hn) hq1)
        _ = _ := by simp
    rw [Finset.card_erase_of_mem hz',Finset.card_erase_of_mem hq] at hc3
    have hc4 : d q≤2 := h2 q hq
    have hlarge : 1<I.card := by
      by_contra hh
      exact hqz ((Finset.card_le_one.mp (le_of_not_gt hh)) q hq z hz)
    omega
  · calc
      _ ≤ ∑ _i∈I, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_not_gt (fun hn => he ⟨i,hi,hn⟩)
      _ = _ := by simp

end BlueP132WideChord

namespace BlueP132WideChord
theorem cross_s_edge_count_disk (I B : Finset Plane) (z a b : Plane) (t s D : ℝ)
    (hz : z ∈ I) (haB : a ∈ B) (hbB : b ∈ B)
    (ht : 0 < t) (hts : t < s) (hsD : s < D) (hwide : D^2 ≤ 2*t^2)
    (hI : ∀ p ∈ I, dist p z ≤ t) (hB : ∀ p ∈ B, dist p z = t) (hAB : dist a b = D)
    (hDD : ∀ p ∈ I ∪ B, ∀ q ∈ I ∪ B, dist p q ≤ D)
    (hgap : ∀ p ∈ I, ∀ q ∈ B, t < dist p q → s ≤ dist p q) :
    ((I ×ˢ B).filter fun x => dist x.1 x.2 = s).card ≤ I.card := by
  classical
  let S (i : Plane) := B.filter fun j => dist i j=s
  have hpair (i : Plane) (hi : i∈I) (y w : Plane) (hy : y∈S i) (hw : w∈S i) (hn : y≠w) :
      (y=a ∨ y=b) ∧ (w=a ∨ w=b) := by
    change y ∈ B.filter _ at hy
    change w ∈ B.filter _ at hw
    obtain ⟨hyB,hyS⟩ := Finset.mem_filter.mp hy
    obtain ⟨hwB,hwS⟩ := Finset.mem_filter.mp hw
    have hdB (u v : Plane) (hum : u∈B) (hvm : v∈B) : dist u v≤D :=
      hDD u (Finset.mem_union_right I hum) v (Finset.mem_union_right I hvm)
    exact double_contact_at_diameter_ends_plane z i a b y w t s D ht hts hsD hwide
      (hI i hi) (hB a haB) (hB b hbB) (hB y hyB) (hB w hwB) hAB
      (hdB y a hyB haB) (hdB y b hyB hbB) (hdB w a hwB haB) (hdB w b hwB hbB)
      (hdB y w hyB hwB) hn hyS hwS (hgap i hi a haB) (hgap i hi b hbB)
  have hsub (i : Plane) (hi : i∈I) (hcard : 1<(S i).card) :
      S i ⊆ ({a,b} : Finset Plane) := by
    obtain ⟨y,hy,w,hw,hn⟩ := Finset.one_lt_card.mp hcard
    intro c hc
    rw [Finset.mem_insert,Finset.mem_singleton]
    by_cases hcy : c=y
    · subst c
      exact (hpair i hi y w hy hw hn).1
    · exact (hpair i hi c y hc hy hcy).1
  have hab : a≠b := by
    intro he
    subst b
    rw [dist_self] at hAB
    linarith only [hAB,ht,hts,hsD]
  have hcard (i : Plane) (hi : i∈I) : (S i).card≤2 := by
    by_cases hbig : 1<(S i).card
    · exact (Finset.card_le_card (hsub i hi hbig)).trans (show ({a,b} : Finset Plane).card≤2 by simp [hab])
    · omega
  have hTwo (i : Plane) (hi : i∈I) (hbig : 1<(S i).card) :
      S i = ({a,b} : Finset Plane) := by
    apply Finset.eq_of_subset_of_card_le (hsub i hi hbig)
    have htwo : ({a,b} : Finset Plane).card=2 := by simp [hab]
    omega
  apply cross_edge_count I B (fun p q => dist p q=s) z hz
  · intro c hc
    rw [dist_comm,hB c hc]
    exact ne_of_lt hts
  · exact hcard
  · intro i hi j hj hich hjch
    by_contra hij
    have hiTwo := hTwo i hi hich
    have hjTwo := hTwo j hj hjch
    have he (p q : Plane) (hQ : S p = ({a,b} : Finset Plane))
        (hq : q∈({a,b} : Finset Plane)) : dist p q=s := by
      have hh : q∈S p := hQ.symm ▸ hq
      exact (Finset.mem_filter.mp hh).2
    have ham : a∈({a,b} : Finset Plane) := by simp
    have hbm : b∈({a,b} : Finset Plane) := by simp
    have h2s : D^2<2*s^2 := by
      have h1 := mul_pos (sub_pos.mpr hts) (show 0<s+t by linarith only [ht,hts])
      nlinarith only [hwide,h1]
    exact wide_no_equal_C4_plane i a j b s D (he i a hiTwo ham)
      (by rw [dist_comm]; exact he j a hjTwo ham) (he j b hjTwo hbm)
      (by rw [dist_comm]; exact he i b hiTwo hbm) hij hab
      (hDD i (Finset.mem_union_left B hi) j (Finset.mem_union_left B hj)) hAB.le h2s

end BlueP132WideChord

namespace BlueP132WideChord

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem equal_chords_same_circle (ux uy vx vy wx wy t s : R)
    (hU : ux^2+uy^2=t^2) (hV : vx^2+vy^2=t^2) (hW : wx^2+wy^2=t^2)
    (hUV : (ux-vx)^2+(uy-vy)^2=s^2)
    (hUW : (ux-wx)^2+(uy-wy)^2=s^2)
    (hne : 0 < (vx-wx)^2+(vy-wy)^2) :
    t^2*((vx-wx)^2+(vy-wy)^2) = s^2*(4*t^2-s^2) := by
  let dx := vx-wx
  let dy := vy-wy
  let ax := vx+wx
  let ay := vy+wy
  have hA : dx*ux+dy*uy=0 := by
    dsimp [dx,dy]
    linear_combination -(1/2:R)*hUV+(1/2:R)*hUW+(1/2:R)*hV-(1/2:R)*hW
  have hB : dx*ax+dy*ay=0 := by
    dsimp [dx,dy,ax,ay]
    linear_combination hV-hW
  have hCross : ux*ay-uy*ax=0 := by
    by_cases hdx : dx=0
    · have hdy : dy≠0 := by
        intro hdy0
        change 0 < dx^2+dy^2 at hne
        rw [hdx,hdy0] at hne
        norm_num at hne
      have hz : dy*(ux*ay-uy*ax)=0 := by linear_combination ux*hB-ax*hA
      exact (mul_eq_zero.mp hz).resolve_left hdy
    · have hz : dx*(ux*ay-uy*ax)=0 := by linear_combination ay*hA-uy*hB
      exact (mul_eq_zero.mp hz).resolve_left hdx
  have hDot : ux*ax+uy*ay=2*t^2-s^2 := by
    dsimp [ax,ay]
    linear_combination hU+(1/2:R)*hV+(1/2:R)*hW-(1/2:R)*hUV-(1/2:R)*hUW
  have hLag : t^2*(ax^2+ay^2)=(2*t^2-s^2)^2 := by
    calc
      _ = (ux^2+uy^2)*(ax^2+ay^2) := by rw [hU]
      _ = (ux*ax+uy*ay)^2+(ux*ay-uy*ax)^2 := by ring
      _ = _ := by rw [hCross,hDot]; ring
  have hPar : ax^2+ay^2+dx^2+dy^2=4*t^2 := by
    dsimp [ax,ay,dx,dy]
    linear_combination 2*hV+2*hW
  change t^2*(dx^2+dy^2)=s^2*(4*t^2-s^2)
  linear_combination t^2*hPar-hLag

theorem same_circle_s_long_degree_le_one (z x y w : Plane) (t s D : ℝ)
    (ht : 0<t) (hts : t<s)
    (hX : dist x z=t) (hY : dist y z=t) (hW : dist w z=t)
    (hXY : dist x y=s) (hXW : dist x w=s)
    (hYW : dist y w≤D) (hsD : s≤D) (hD : D^2≤2*t^2) :
    y=w := by
  by_contra hn
  have hx : ((x 0-z 0)^2+(x 1-z 1)^2)=t^2 := by
    change sd (x 0) (x 1) (z 0) (z 1)=t^2
    rw [coord_sd_eq_dist_sq,hX]
  have hy : ((y 0-z 0)^2+(y 1-z 1)^2)=t^2 := by
    change sd (y 0) (y 1) (z 0) (z 1)=t^2
    rw [coord_sd_eq_dist_sq,hY]
  have hw : ((w 0-z 0)^2+(w 1-z 1)^2)=t^2 := by
    change sd (w 0) (w 1) (z 0) (z 1)=t^2
    rw [coord_sd_eq_dist_sq,hW]
  have hxy : ((x 0-z 0)-(y 0-z 0))^2+((x 1-z 1)-(y 1-z 1))^2=s^2 := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    change sd (x 0) (x 1) (y 0) (y 1)=s^2
    rw [coord_sd_eq_dist_sq,hXY]
  have hxw : ((x 0-z 0)-(w 0-z 0))^2+((x 1-z 1)-(w 1-z 1))^2=s^2 := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    change sd (x 0) (x 1) (w 0) (w 1)=s^2
    rw [coord_sd_eq_dist_sq,hXW]
  have hyw : 0<((y 0-z 0)-(w 0-z 0))^2+((y 1-z 1)-(w 1-z 1))^2 := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    change 0<sd (y 0) (y 1) (w 0) (w 1)
    rw [coord_sd_eq_dist_sq]
    exact pow_pos (dist_pos.mpr hn) 2
  have hE := equal_chords_same_circle (x 0-z 0) (x 1-z 1) (y 0-z 0) (y 1-z 1)
    (w 0-z 0) (w 1-z 1) t s hx hy hw hxy hxw hyw
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hE
  change t^2*sd (y 0) (y 1) (w 0) (w 1) = s^2*(4*t^2-s^2) at hE
  rw [coord_sd_eq_dist_sq] at hE
  have hDn : 0≤D := le_trans dist_nonneg hYW
  have hs2 : s^2≤D^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsD) (show 0≤D+s by linarith only [hDn,ht,hts])]
  have hy2 : dist y w^2≤D^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hYW) (add_nonneg hDn (dist_nonneg : 0≤dist y w))]
  have hle : 2*t^2*s^2≤s^2*(4*t^2-s^2) := by
    have hx2 : 0≤2*t^2-s^2 := by linarith only [hs2,hD]
    nlinarith only [mul_nonneg hx2 (sq_nonneg s)]
  have hBound := mul_le_mul_of_nonneg_left hy2 (sq_nonneg t)
  have hpos : 0<t^2 := pow_pos ht 2
  have hlt : t^2*D^2 < t^2*(2*s^2) := by
    apply mul_lt_mul_of_pos_left _ hpos
    nlinarith only [hD,mul_pos (sub_pos.mpr hts) (show 0<s+t by linarith only [ht,hts])]
  have hchain : t^2*(2*s^2)≤t^2*dist y w^2 := by
    rw [hE]
    nlinarith only [hle]
  exact (not_lt_of_ge (hchain.trans hBound)) hlt

end BlueP132WideChord

namespace BlueP132WideChord
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem shell_diameter_from_endpoint_unique (ax ay bx by0 yx yy t : R)
    (ht : 0<t) (ha : norm2 ax ay=t^2) (hb : norm2 bx by0=t^2)
    (hy : norm2 yx yy=t^2)
    (hc0 : 0≤dot2 ax ay bx by0) (hc1 : dot2 ax ay bx by0<t^2)
    (hua : dot2 yx yy ax ay=dot2 ax ay bx by0)
    (hub : dot2 ax ay bx by0≤dot2 yx yy bx by0)
    (hUb : dot2 yx yy bx by0≤t^2) :
    yx=bx ∧ yy=by0 := by
  let c := dot2 ax ay bx by0
  have hca : c≤dot2 yx yy ax ay := hua.ge
  have hUa : dot2 yx yy ax ay≤t^2 := hua.trans_le hc1.le
  obtain ⟨N,A,B,hN,hA,hB,hyx,hyy⟩ :=
    shell_cone_weights ax ay bx by0 yx yy t ht ha hb hc0 hc1 hca hub hUa hUb
  have hNorm : (A+B)^2*t^2-2*A*B*(t^2-c)=N^2*t^2 := by
    calc
      _ = (A*ax+B*bx)^2+(A*ay+B*by0)^2 := by
        unfold c dot2 norm2 at *
        linear_combination -(A^2)*ha-(B^2)*hb
      _ = _ := by
        rw [←hyx,←hyy]
        unfold norm2 at hy
        linear_combination (N^2)*hy
  have hSum : N≤A+B := by
    by_contra hn
    have h1 := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
      (show 0<N+(A+B) by linarith only [hN,hA,hB])
    have hnSq : (A+B)^2<N^2 := by nlinarith only [h1]
    have h2 := mul_lt_mul_of_pos_right hnSq (pow_pos ht 2)
    have h3 : 0≤2*A*B*(t^2-c) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) (sub_nonneg.mpr hc1.le)
    linarith only [hNorm,h2,h3]
  have hEq : N*c=A*t^2+B*c := by
    unfold c dot2 norm2 at *
    linear_combination -(N)*hua+ax*hyx+ay*hyy+A*ha
  have hA0 : A=0 := by
    by_contra hh
    have hn := mul_nonneg (sub_nonneg.mpr hSum) (show 0≤c from hc0)
    have hp := mul_pos (lt_of_le_of_ne hA (Ne.symm hh)) (sub_pos.mpr (show c<t^2 from hc1))
    linarith only [hEq,hn,hp]
  have hBN : B=N := by
    rw [hA0] at hNorm hSum
    norm_num at hNorm hSum
    have hSq : B^2=N^2 := by
      exact hNorm.resolve_right (ne_of_gt ht)
    by_contra hh
    have h1 := mul_pos (sub_pos.mpr (lt_of_le_of_ne hSum (Ne.symm hh)))
      (show 0<B+N by linarith only [hN,hB])
    nlinarith only [h1,hSq]
  rw [hA0,hBN,zero_mul,zero_add] at hyx hyy
  exact ⟨mul_left_cancel₀ (ne_of_gt hN) hyx,mul_left_cancel₀ (ne_of_gt hN) hyy⟩

end BlueP132WideChord

namespace BlueP132WideChord
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem shell_long_edge_touches_diameter (ax ay bx by0 yx yy wx wy t : R)
    (ht : 0<t) (ha : norm2 ax ay=t^2) (hb : norm2 bx by0=t^2)
    (hy : norm2 yx yy=t^2) (hw : norm2 wx wy=t^2)
    (hc0 : 0≤dot2 ax ay bx by0) (hc1 : dot2 ax ay bx by0<t^2)
    (hyA : dot2 ax ay bx by0≤dot2 yx yy ax ay)
    (hyB : dot2 ax ay bx by0≤dot2 yx yy bx by0)
    (hwA : dot2 ax ay bx by0≤dot2 wx wy ax ay)
    (hwB : dot2 ax ay bx by0≤dot2 wx wy bx by0)
    (ht0 : 0<dot2 wx wy yx yy)
    (hgapA : dot2 wx wy ax ay<dot2 wx wy yx yy →
      dot2 wx wy ax ay=dot2 ax ay bx by0)
    (hgapB : dot2 wx wy bx by0<dot2 wx wy yx yy →
      dot2 wx wy bx by0=dot2 ax ay bx by0) :
    ((yx=ax ∧ yy=ay) ∨ (yx=bx ∧ yy=by0)) ∨
      ((wx=ax ∧ wy=ay) ∨ (wx=bx ∧ wy=by0)) := by
  have upper (ux uy vx vy : R) (hu : norm2 ux uy=t^2) (hv : norm2 vx vy=t^2) :
      dot2 ux uy vx vy≤t^2 := by
    have hh : norm2 (ux-vx) (uy-vy)=2*t^2-2*dot2 ux uy vx vy := by
      unfold norm2 dot2 at *
      linear_combination hu+hv
    have hn : 0≤norm2 (ux-vx) (uy-vy) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [hn,hh]
  have cc : dot2 bx by0 ax ay=dot2 ax ay bx by0 := by unfold dot2; ring
  by_cases hltA : dot2 wx wy ax ay<dot2 wx wy yx yy
  · exact Or.inr (Or.inr (shell_diameter_from_endpoint_unique ax ay bx by0 wx wy t
      ht ha hb hw hc0 hc1 (hgapA hltA) hwB (upper _ _ _ _ hw hb)))
  by_cases hltB : dot2 wx wy bx by0<dot2 wx wy yx yy
  · exact Or.inr (Or.inl (shell_diameter_from_endpoint_unique bx by0 ax ay wx wy t
      ht hb ha hw (cc.symm ▸ hc0) (cc.symm ▸ hc1) ((hgapB hltB).trans cc.symm)
      (cc.symm ▸ hwA) (upper _ _ _ _ hw ha)))
  · exact Or.inl (shell_positive_functional_min_at_endpoint ax ay bx by0 yx yy t wx wy _
      ht ht0 ha hb hy hc0 hc1 hyA hyB (upper _ _ _ _ hy ha) (upper _ _ _ _ hy hb)
      (le_of_not_gt hltA) (le_of_not_gt hltB) rfl)
end BlueP132WideChord

namespace BlueP132WideChord

theorem shell_s_edge_touches_diameter_plane (z a b y w : Plane) (t s D : ℝ)
    (ht : 0<t) (hsD : s<D) (hs0 : 0≤s) (hwide : D^2≤2*t^2)
    (ha : dist a z=t) (hb : dist b z=t)
    (hy : dist y z=t) (hw : dist w z=t) (hAB : dist a b=D)
    (hYA : dist y a≤D) (hYB : dist y b≤D)
    (hWA : dist w a≤D) (hWB : dist w b≤D)
    (hYW : dist w y=s)
    (hgapA : s<dist w a → dist w a=D) (hgapB : s<dist w b → dist w b=D) :
    (y=a ∨ y=b) ∨ (w=a ∨ w=b) := by
  let X (v : Plane) := v 0-z 0
  let Y (v : Plane) := v 1-z 1
  have hsDsq : s^2<D^2 := by
    have hh := mul_pos (sub_pos.mpr hsD) (show 0<D+s by linarith only [hsD,hs0])
    nlinarith only [hh]
  have hSq {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith only [hx,hxy])
    nlinarith only [hh]
  have hR (v : Plane) : norm2 (X v) (Y v)=dist v z ^ 2 := by
    simpa only [norm2,X,Y,sd] using coord_sd_eq_dist_sq v z
  have hdist (u v : Plane) :
      (X u-X v)^2+(Y u-Y v)^2=dist u v ^ 2 := by
    rw [← coord_sd_eq_dist_sq]
    unfold X Y sd
    ring
  have hdot (u v : Plane) :
      2*dot2 (X u) (Y u) (X v) (Y v) =
        dist u z ^ 2+dist v z ^ 2-dist u v ^ 2 := by
    rw [← hR u,← hR v,← hdist u v]
    unfold dot2 norm2
    ring
  have abdot := hdot a b
  rw [ha,hb,hAB] at abdot
  have hc0 : 0≤dot2 (X a) (Y a) (X b) (Y b) := by linarith only [abdot,hwide]
  have hc1 : dot2 (X a) (Y a) (X b) (Y b)<t^2 := by
    have hd := pow_pos (hs0.trans_lt hsD) 2
    linarith only [abdot,hd]
  have hmdot (u v : Plane) (hu : dist u z=t) (hv : dist v z=t) (hd : dist u v≤D) :
      dot2 (X a) (Y a) (X b) (Y b)≤dot2 (X u) (Y u) (X v) (Y v) := by
    have hx := hdot u v
    rw [hu,hv] at hx
    have hd' := hSq dist_nonneg hd
    linarith only [hx,abdot,hd']
  have wydot := hdot w y
  rw [hw,hy,hYW] at wydot
  have hP : 0<dot2 (X w) (Y w) (X y) (Y y) := by linarith only [wydot,hwide,hsDsq]
  have hnear (u : Plane) (hu : dist u z=t) (hg : s<dist w u → dist w u=D) :
      dot2 (X w) (Y w) (X u) (Y u)<dot2 (X w) (Y w) (X y) (Y y) →
        dot2 (X w) (Y w) (X u) (Y u)=dot2 (X a) (Y a) (X b) (Y b) := by
    have hd := hdot w u
    rw [hw,hu] at hd
    intro hh
    have hj : s<dist w u := by
      by_contra hn
      have hSq' := hSq dist_nonneg (le_of_not_gt hn)
      linarith only [hd,wydot,hh,hSq']
    rw [hg hj] at hd
    linarith only [hd,abdot]
  have lift_eq (u v : Plane) (h : X u=X v ∧ Y u=Y v) : u=v := by
    have h0 : u 0=v 0 := by
      have hh := h.1
      change u 0-z 0=v 0-z 0 at hh
      linarith only [hh]
    have h1 : u 1=v 1 := by
      have hh := h.2
      change u 1-z 1=v 1-z 1 at hh
      linarith only [hh]
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hh := shell_long_edge_touches_diameter (X a) (Y a) (X b) (Y b) (X y) (Y y)
      (X w) (Y w) t ht (by rw [hR,ha]) (by rw [hR,hb]) (by rw [hR,hy]) (by rw [hR,hw])
      hc0 hc1 (hmdot y a hy ha hYA) (hmdot y b hy hb hYB)
      (hmdot w a hw ha hWA) (hmdot w b hw hb hWB) hP (hnear a ha hgapA) (hnear b hb hgapB)
  exact hh.imp (fun h => h.imp (lift_eq y a) (lift_eq y b))
    (fun h => h.imp (lift_eq w a) (lift_eq w b))
end BlueP132WideChord

namespace BlueP132WideChord
theorem shell_edge_count_from_endpoints {P : Type*} [DecidableEq P]
    (B K : Finset P) (r : P → P → Prop) [∀ p q, Decidable (r p q)]
    (hsym : ∀ p q, r p q → r q p)
    (hend : ∀ p∈B, ∀ q∈B, r p q → p∈K ∨ q∈K)
    (hone : ∀ p∈K, (B.filter (r p)).card≤1) :
    ((B ×ˢ B).filter fun p => r p.1 p.2).card≤2*K.card := by
  let L := (K ×ˢ B).filter fun p => r p.1 p.2
  let R := L.map (Equiv.prodComm P P).toEmbedding
  have hL : L.card≤K.card := by
    apply Finset.card_le_card_of_injOn (f := Prod.fst)
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      have hP := Finset.mem_filter.mp hp
      have hQ := Finset.mem_filter.mp hq
      have hpK := (Finset.mem_product.mp hP.1).1
      have hpB := (Finset.mem_product.mp hP.1).2
      have hqB := (Finset.mem_product.mp hQ.1).2
      have hQ' : r p.1 q.2 := hpq.symm ▸ hQ.2
      exact Prod.ext hpq (Finset.card_le_one.mp (hone p.1 hpK)
        p.2 (Finset.mem_filter.mpr ⟨hpB,hP.2⟩)
        q.2 (Finset.mem_filter.mpr ⟨hqB,hQ'⟩))
  have hR : R.card=L.card := Finset.card_map _
  have hsub : ((B ×ˢ B).filter fun p => r p.1 p.2) ⊆ L∪R := by
    intro p hp
    have hP := Finset.mem_filter.mp hp
    obtain ⟨hpB,hqB⟩ := Finset.mem_product.mp hP.1
    apply Finset.mem_union.mpr
    rcases hend p.1 hpB p.2 hqB hP.2 with hk | hk
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk,hqB⟩,hP.2⟩
    · right
      apply Finset.mem_map.mpr
      exact ⟨(p.2,p.1),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hk,hpB⟩,hsym _ _ hP.2⟩,rfl⟩
  have hcc := Finset.card_le_card hsub
  have hh := Finset.card_union_le L R
  omega
end BlueP132WideChord

namespace BlueP132WideChord
theorem shell_s_edge_count_disk (B : Finset Plane) (z a b : Plane) (t s D : ℝ)
    (haB : a∈B) (hbB : b∈B) (ht : 0<t) (hts : t<s) (hsD : s<D)
    (hwide : D^2≤2*t^2)
    (hB : ∀ p∈B, dist p z=t) (hAB : dist a b=D)
    (hDD : ∀ p∈B, ∀ q∈B, dist p q≤D)
    (hgap : ∀ p∈B, ∀ q∈B, s<dist p q → dist p q=D) :
    ((B ×ˢ B).filter fun x => dist x.1 x.2=s).card≤4 := by
  classical
  let K := ({a,b} : Finset Plane)
  have hK : K ⊆ B := by
    intro p hp
    change p∈({a,b} : Finset Plane) at hp
    rw [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact haB
    · exact hbB
  have h := shell_edge_count_from_endpoints B K (fun p q => dist p q=s)
    (fun p q he => (dist_comm q p).trans he) ?_ ?_
  · have hK2 : K.card≤2 := by
      by_cases hh : a=b <;> simp [K,hh]
    omega
  · intro y hy w hw hyw
    have hh := shell_s_edge_touches_diameter_plane z a b y w t s D ht hsD (ht.le.trans hts.le)
      hwide (hB a haB) (hB b hbB) (hB y hy) (hB w hw) hAB
      (hDD y hy a haB) (hDD y hy b hbB) (hDD w hw a haB) (hDD w hw b hbB)
      ((dist_comm w y).trans hyw) (hgap w hw a haB) (hgap w hw b hbB)
    exact hh.imp (fun h => by simpa [K] using h) (fun h => by simpa [K] using h)
  · intro p hp
    apply Finset.card_le_one.mpr
    intro y hy w hw
    obtain ⟨hyB,hyS⟩ := Finset.mem_filter.mp hy
    obtain ⟨hwB,hwS⟩ := Finset.mem_filter.mp hw
    exact same_circle_s_long_degree_le_one z p y w t s D ht hts
      (hB p (hK hp)) (hB y hyB) (hB w hwB) hyS hwS (hDD y hyB w hwB) hsD.le hwide

end BlueP132WideChord

namespace BlueP132WideChord
theorem exact_shell_cross_budget :
(open scoped Classical in
∀ (A : Finset (EuclideanSpace ℝ (Fin 2))),
  let R := A.offDiag.image (fun p => dist p.1 p.2)
  ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
  ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
  ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
  D^2 ≤ 2*t^2 →
  ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
  (∀ p ∈ A, dist p z ≤ t) →
  let I := A.filter (fun p => dist p z < t)
  let B := A.filter (fun p => dist p z = t)
  ((B.product B).filter (fun p => dist p.1 p.2 = s)).card +
    2*((I.product B).filter (fun p => dist p.1 p.2 = s)).card ≤ 2*I.card + 4) := by
  let cross_le := cross_s_edge_count_disk
  let shell_le := shell_s_edge_count_disk
  classical
  intro A R D hDR hmax s hsR hsD hsmax t htR hts htmax hwide z hz a ha b hb hza hzb hab hcap
  have ht0 : 0<t := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp htR
    have hm := Finset.mem_offDiag.mp hp
    rw [←he]
    exact dist_pos.mpr hm.2.2
  have h0D : 0≤D := ((ht0.le.trans hts.le).trans hsD.le)
  have hmem (p q : EuclideanSpace ℝ (Fin 2)) (hp : p∈A) (hq : q∈A) (hpq : p≠q) :
      dist p q∈R :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩,rfl⟩
  have hDD (p q : EuclideanSpace ℝ (Fin 2)) (hp : p∈A) (hq : q∈A) : dist p q≤D := by
    by_cases he : p=q
    · subst q
      simpa only [dist_self] using h0D
    · exact hmax (dist p q) (hmem p q hp hq he)
  have hgap (p q : EuclideanSpace ℝ (Fin 2)) (hp : p∈A) (hq : q∈A) (ht' : t<dist p q) :
      s≤dist p q := by
    by_contra hn
    have hn' : dist p q<s := lt_of_not_ge hn
    have hpq : p≠q := by
      intro he
      subst q
      rw [dist_self] at ht'
      exact (not_lt_of_ge ht0.le) ht'
    exact (not_le_of_gt ht') (htmax _ (hmem p q hp hq hpq) hn')
  have htop (p q : EuclideanSpace ℝ (Fin 2)) (hp : p∈A) (hq : q∈A) (hs' : s<dist p q) :
      dist p q=D := by
    have hpq : p≠q := by
      intro he
      subst q
      rw [dist_self] at hs'
      exact (not_lt_of_ge (ht0.le.trans hts.le)) hs'
    have hd := hmem p q hp hq hpq
    rcases lt_or_eq_of_le (hmax _ hd) with h | h
    · exact False.elim ((not_le_of_gt hs') (hsmax _ hd h))
    · exact h
  let I := A.filter (fun p => dist p z < t)
  let B := A.filter (fun p => dist p z = t)
  have hzI : z∈I := Finset.mem_filter.mpr ⟨hz,by simpa only [dist_self] using ht0⟩
  have haB : a∈B := Finset.mem_filter.mpr ⟨ha,(dist_comm a z).trans hza⟩
  have hbB : b∈B := Finset.mem_filter.mpr ⟨hb,(dist_comm b z).trans hzb⟩
  have H1 (p : EuclideanSpace ℝ (Fin 2)) (hp : p∈I ∪ B) : p∈A :=
    (Finset.mem_union.mp hp).elim
      (fun hi => (Finset.mem_filter.mp hi).1)
      (fun hb' => (Finset.mem_filter.mp hb').1)
  have H2 (p : EuclideanSpace ℝ (Fin 2)) (hp : p∈B) : dist p z=t :=
    (Finset.mem_filter.mp hp).2
  have hc := cross_le I B z a b t s D hzI haB hbB ht0 hts hsD hwide
    (fun p hp => (Finset.mem_filter.mp hp).2.le) H2 hab
    (fun p hp q hq => hDD p q (H1 p hp) (H1 q hq))
    (fun p hp q hq => hgap p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
  have hsh := shell_le B z a b t s D haB hbB ht0 hts hsD hwide H2 hab
    (fun p hp q hq => hDD p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
    (fun p hp q hq => htop p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
  change ((I.product B).filter (fun p => dist p.1 p.2=s)).card ≤ I.card at hc
  change ((B.product B).filter (fun p => dist p.1 p.2=s)).card ≤ 4 at hsh
  change ((B.product B).filter (fun p => dist p.1 p.2=s)).card +
    2*((I.product B).filter (fun p => dist p.1 p.2=s)).card ≤ 2*I.card+4
  omega
end BlueP132WideChord
#print axioms BlueP132WideChord.exact_shell_cross_budget
