import Lean
namespace BlueFour
def gramZ (i j l V : Int) : Prop :=
  let U := 1+i*j
  let f := V - 1 + l^2
  (2*l*(U+V-3)-(i+j)*f)^2 = (4*U-(i+j)^2)*(4*V*l^2-f^2)
def test (i j l : Int) : Bool :=
  if i = 0 ∨ j = 0 ∨ i = j ∨ l = 0 ∨ l = i ∨ l = j ∨ i+2 < j ∨ j+2 < i then true else
  let U := 1+i*j
  ([0,3,-3] : List Int).all (fun k =>
    let V := U+k
    let f := V-1+l^2
    decide (U ≤ 0 ∨ V ≤ 0 ∨ (2*l*(U+V-3)-(i+j)*f)^2 ≠ (4*U-(i+j)^2)*(4*V*l^2-f^2)))
def line := (List.range 15).map (fun k : Nat => (k:Int)-7)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem alltest : line.all (fun i => line.all (fun j => line.all (test i j))) = true := by
  decide +kernel
theorem line_mem (x : Int) (hx : -7 ≤ x) (hx' : x ≤ 7) : x ∈ line := by
  exact List.mem_map.mpr ⟨(x+7).toNat,List.mem_range.mpr (by omega),by omega⟩
theorem gramInt (i j l V : Int) (hi : -7 ≤ i) (hi' : i ≤ 7) (hj : -7 ≤ j) (hj' : j ≤ 7)
    (hl : -7 ≤ l) (hl' : l ≤ 7) (hin : i ≠ 0) (hjn : j ≠ 0) (hln : l ≠ 0)
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hg : i ≤ j+2) (hg' : j ≤ i+2)
    (hu : 0 < 1+i*j) (hv : 0 < V)
    (hd : V = 1+i*j ∨ V = 1+i*j+3 ∨ V = 1+i*j-3) : ¬ gramZ i j l V := by
  have a := List.all_eq_true.mp alltest i (line_mem i hi hi')
  have b := List.all_eq_true.mp a j (line_mem j hj hj')
  have ht := List.all_eq_true.mp b l (line_mem l hl hl')
  unfold test at ht
  rw [if_neg (by omega)] at ht
  obtain ⟨k,hk,hv'⟩ : ∃ k ∈ ([0,3,-3] : List Int), V = 1+i*j+k := by
    rcases hd with hd|hd|hd
    · exact ⟨0,by simp,by omega⟩
    · exact ⟨3,by simp,by omega⟩
    · exact ⟨-3,by simp,by omega⟩
  have hh := of_decide_eq_true (List.all_eq_true.mp ht k hk)
  subst V
  exact (hh.resolve_left (by omega)).resolve_left (by omega)
#print axioms gramInt
end BlueFour
