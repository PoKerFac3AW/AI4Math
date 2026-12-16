import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic

abbrev PMScan0SplitChild0 : Prop :=
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309000 → len = 83 →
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

abbrev PMScan0SplitChild1 : Prop :=
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309083 → len = 350 →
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

abbrev PMScan0SplitChild2 : Prop :=
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309433 → len = 336 →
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

abbrev PMScan0SplitChild3 : Prop :=
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309769 → len = 431 →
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

theorem pmScan0FourWindowGlue
  (p411_scan0_band_309000_309083 : PMScan0SplitChild0)
  (p411_scan0_band_309083_309433 : PMScan0SplitChild1)
  (p411_scan0_band_309433_309769 : PMScan0SplitChild2)
  (p411_scan0_band_309769_310200 : PMScan0SplitChild3) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309000 → len = 1200 →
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
:= by
  intro bits hBits lo len hLo hLen
  subst lo
  subst len
  have ha := p411_scan0_band_309000_309083 bits hBits 309000 83 rfl rfl
  have hb := p411_scan0_band_309083_309433 bits hBits 309083 350 rfl rfl
  have hc := p411_scan0_band_309433_309769 bits hBits 309433 336 rfl rfl
  have hd := p411_scan0_band_309769_310200 bits hBits 309769 431 rfl rfl
  dsimp only at ha hb hc hd ⊢
  have hcat : List.range' 309000 1200 =
      List.range' 309000 83 ++ List.range' 309083 350 ++
      List.range' 309433 336 ++ List.range' 309769 431 := by
    have h1 : List.range' 309000 83 ++ List.range' 309083 350 = List.range' 309000 433 :=
      List.range'_append_1 (s := 309000) (m := 83) (n := 350)
    have h2 : List.range' 309000 433 ++ List.range' 309433 336 = List.range' 309000 769 :=
      List.range'_append_1 (s := 309000) (m := 433) (n := 336)
    have h3 : List.range' 309000 769 ++ List.range' 309769 431 = List.range' 309000 1200 :=
      List.range'_append_1 (s := 309000) (m := 769) (n := 431)
    rw [h1,h2,h3]
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨ha,hb,hc,hd⟩

#print axioms pmScan0FourWindowGlue
