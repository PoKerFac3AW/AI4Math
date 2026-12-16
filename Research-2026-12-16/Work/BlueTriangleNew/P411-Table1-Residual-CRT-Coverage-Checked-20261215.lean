import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace BlueP411ResidualCRT

theorem affineQuotient (F G d r q : ℕ) (hf : 0 < F)
    (hd : d + G = F) (hc : G*r+1 = 4*F*q) :
    (d*r+F-1)/F + 4*q = r+1 := by
  have he : F*(4*q) = G*r+1 := by
    calc
      F*(4*q) = 4*F*q := by ring
      _ = G*r+1 := hc.symm
  have hs : d*r+G*r = F*r := by rw [← Nat.add_mul, hd]
  have hz : d*r+F-1+F*(4*q) = F*(r+1) := by
    rw [he, Nat.mul_add, Nat.mul_one]
    omega
  have hR : F*(r+1)/F = r+1 := by
    simpa only [Nat.zero_add, Nat.zero_div] using (Nat.add_mul_div_left 0 (r+1) hf)
  calc
    (d*r+F-1)/F + 4*q = (d*r+F-1+F*(4*q))/F := (Nat.add_mul_div_left _ _ hf).symm
    _ = F*(r+1)/F := congrArg (fun x : ℕ => x/F) hz
    _ = r+1 := hR

theorem affineFive (F G d r q J : ℕ) (hf : 0 < F)
    (hd : d + G = F) (hc : G*r+1 = 4*F*q) (hg : (G : ZMod 5)=0) :
    (F : ZMod 5) *
      (((((d*r+F-1)/F : ℕ) : ZMod 5) + 4*(d : ZMod 5)*(J : ZMod 5)) -
        ((r : ZMod 5) + 4*(F : ZMod 5)*(J : ZMod 5)) - 1) = -1 := by
  have ht := congrArg (fun n : ℕ => (n : ZMod 5)) (affineQuotient F G d r q hf hd hc)
  have hcert := congrArg (fun n : ℕ => (n : ZMod 5)) hc
  have he := congrArg (fun n : ℕ => (n : ZMod 5)) hd
  push_cast at ht hcert he
  have hdf : (d : ZMod 5)=(F : ZMod 5) := by simpa only [hg, add_zero] using he
  rw [hdf]
  calc
    (F : ZMod 5) * (((((d*r+F-1)/F : ℕ) : ZMod 5)+4*(F : ZMod 5)*(J : ZMod 5)) -
        ((r : ZMod 5)+4*(F : ZMod 5)*(J : ZMod 5))-1) =
        -(4*(F : ZMod 5)*(q : ZMod 5)) := by
       linear_combination (F : ZMod 5) * ht
    _ = -1 := by rw [← hcert, hg, zero_mul, zero_add]

theorem crt15 (J : ℕ) :
    Nat.mod J 15 = Nat.mod (10*(Nat.mod J 3) + 6*(Nat.mod J 5)) 15 := by
  let w := 10*(Nat.mod J 3) + 6*(Nat.mod J 5)
  change Nat.mod J 15 = Nat.mod w 15
  have h3 : Nat.mod J 3 + 3*(J/3)=J := Nat.mod_add_div J 3
  have h5 : Nat.mod J 5 + 5*(J/5)=J := Nat.mod_add_div J 5
  have h15 : Nat.mod J 15 + 15*(J/15)=J := Nat.mod_add_div J 15
  have hw : Nat.mod w 15 + 15*(w/15)=w := Nat.mod_add_div w 15
  have hJL : Nat.mod J 15 < 15 := Nat.mod_lt J (by decide)
  have hwL : Nat.mod w 15 < 15 := Nat.mod_lt w (by decide)
  have he : w=10*(Nat.mod J 3) + 6*(Nat.mod J 5) := rfl
  omega

theorem withinTwo (J : ℕ) (hJ : J<30) :
    let w := Nat.mod (10*(Nat.mod J 3) + 6*(Nat.mod J 5)) 15
    J=w ∨ J=w+15 := by
  dsimp
  rw [← crt15]
  have h15 : Nat.mod J 15 + 15*(J/15)=J := Nat.mod_add_div J 15
  have hJ2 : J/15<2 := (Nat.div_lt_iff_lt_mul (by decide : 0<15)).mpr (by simpa using hJ)
  omega

end BlueP411ResidualCRT


namespace BlueP411ResidualCRT

def joins (A B : List ℕ) : List ℕ :=
  A.flatMap (fun a => B.map (fun b => Nat.mod (10*a+6*b) 15))

def remaining (hi : ℕ) (A B : List ℕ) : List ℕ :=
  let z := joins A B
  (z ++ z.map (fun w => w+15)).filter (fun j => decide (1≤j ∧ j≤hi))

theorem mem_of_residues {J hi : ℕ} {A B : List ℕ} (hLo : 1≤J) (hHi : J≤hi) (hCap : J<30)
    (hA : Nat.mod J 3 ∈ A) (hB : Nat.mod J 5 ∈ B) :
    J ∈ remaining hi A B := by
  let w := Nat.mod (10*(Nat.mod J 3)+6*(Nat.mod J 5)) 15
  have hw : w ∈ joins A B := by
    unfold joins
    apply List.mem_flatMap.mpr
    exact ⟨Nat.mod J 3,hA,List.mem_map.mpr ⟨Nat.mod J 5,hB,rfl⟩⟩
  have h := withinTwo J hCap
  change J=w ∨ J=w+15 at h
  apply List.mem_filter.mpr
  refine ⟨List.mem_append.mpr ?_, decide_eq_true ⟨hLo,hHi⟩⟩
  rcases h with hj|hj
  · exact Or.inl (hj.symm ▸ hw)
  · exact Or.inr (List.mem_map.mpr ⟨w,hw,hj.symm⟩)

theorem checker_sound {hi : ℕ} (hCap : hi<30) {A B : List ℕ}
    (see3 see5 seeHigher : ℕ → Bool)
    (h3 : ∀ J, see3 J = false → Nat.mod J 3 ∈ A)
    (h5 : ∀ J, see5 J = false → Nat.mod J 5 ∈ B)
    (hh : ∀ J ∈ remaining hi A B, seeHigher J = true) :
    ∀ J, 1≤J → J≤hi → (see3 J || see5 J || seeHigher J) = true := by
  intro J hLo hHi
  cases hJ3 : see3 J with
  | true => simp
  | false =>
    cases hJ5 : see5 J with
    | true => simp
    | false =>
      have hr := mem_of_residues hLo hHi (hHi.trans_lt hCap) (h3 J hJ3) (h5 J hJ5)
      simp [hh J hr]

end BlueP411ResidualCRT

#print axioms BlueP411ResidualCRT.mem_of_residues
#print axioms BlueP411ResidualCRT.checker_sound
