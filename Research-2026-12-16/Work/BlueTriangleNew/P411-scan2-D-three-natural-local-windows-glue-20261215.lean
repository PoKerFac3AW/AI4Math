import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Intervals
section
namespace ProofMesh.Node_blue_p411_scan2_312703_313200
example : Prop := (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 312703 → len = 136 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)
example : Prop := (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 312839 → len = 170 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)
example : Prop := (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 313009 → len = 191 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)
theorem goal (blue_p411_scan2_312703_312839_self : (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 312703 → len = 136 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)) (blue_p411_scan2_312839_313009_self : (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 312839 → len = 170 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)) (blue_p411_scan2_313009_313200_self : (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 313009 → len = 191 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
)) : (
  ∀ bits : ℕ, bits = 26 →
  ∀ lo len : ℕ, lo = 312703 → len = 497 →
  let a : ℕ := 1296*(1307-1)
  let b : ℕ := 1295*1307
  let test (s v : ℕ) : Bool :=
    let f := a*(s-1)*(v-1)
    let e := f-b*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
  ((List.range' lo len).all fun t =>
    !ok t || (
    let A := a*(t-1)
    let B := b*t
    let topU := min (17*A/(8*(A-B))) (cut (test t))
    (List.range' (t+1) (min 653999 topU - t)).all fun u =>
    !ok u || (
    let F := A*(u-1)
    let G := B*u
    let d := F-G
    let H := 2*F/d
    let K := Nat.sqrt (H*(H+1)/(4*d))+1
    let X := max u (F/d)+1+K
    (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range (83+1)).any (fun b =>
            decide b.Prime && (P % b == 0 ||
              if b == 2 then T % 2 != 0 else
               (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
        else true
    else true)))) = true
) :=
  by
    intro bits hBits lo len hLo hLen
    subst lo
    subst len
    have ha := blue_p411_scan2_312703_312839_self bits hBits 312703 136 rfl rfl
    have hb := blue_p411_scan2_312839_313009_self bits hBits 312839 170 rfl rfl
    have hc := blue_p411_scan2_313009_313200_self bits hBits 313009 191 rfl rfl
    dsimp only at ha hb hc ⊢
    have h : List.range' 312703 497 =
        List.range' 312703 136 ++ List.range' 312839 170 ++ List.range' 313009 191 := by
      have h1 : List.range' 312703 136 ++ List.range' 312839 170 = List.range' 312703 306 :=
        List.range'_append_1 (s := 312703) (m := 136) (n := 170)
      have h2 : List.range' 312703 306 ++ List.range' 313009 191 = List.range' 312703 497 :=
        List.range'_append_1 (s := 312703) (m := 306) (n := 191)
      rw [h1,h2]
    rw [h]
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨ha,hb,hc⟩
end ProofMesh.Node_blue_p411_scan2_312703_313200
end

#print axioms ProofMesh.Node_blue_p411_scan2_312703_313200.goal
