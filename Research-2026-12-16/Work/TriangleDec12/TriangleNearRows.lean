import TriangleNear
open Classical Finset TriangleTail
namespace TrianglePrimitive
noncomputable section
abbrev Row := ℕ × ℕ × ℕ
-- (a,p,q): p divides a and q divides M-a.
def nearRows (M P G : ℕ) := ((range (M+1)) ×ˢ (range (M+1)) ×ˢ (range (M+1))).filter
  fun x : Row => x.2.1 ∈ primesAbove P x.1 ∧ x.2.2 ∈ primesAbove P (M-x.1) ∧
    x.2.1 < x.2.2 ∧ x.2.2 - x.2.1 ≤ G

def code (M : ℕ) (x : Row) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
  ⟨x.2.2-x.2.1, x.1/x.2.1 + (M-x.1)/x.2.2, (M-x.1)/x.2.2⟩

theorem decode (M P G : ℕ) (x : Row) (hx : x ∈ nearRows M P G) :
    let g := (code M x).1
    let k := (code M x).2.1
    let v := (code M x).2.2
    g ∈ Ioc 0 G ∧ k ∈ Ioc 0 (M/(P+1)) ∧ v ∈ slots M k g ∧
      k*x.2.1 + g*v = M ∧ (k-v)*x.2.1 = x.1 ∧ x.2.1+g=x.2.2 := by
  rcases x with ⟨a,p,q⟩
  simp only [nearRows,mem_filter,mem_product,mem_range,primesAbove,Nat.mem_properDivisors] at hx
  obtain ⟨⟨ha,_⟩,⟨⟨⟨hp,pa⟩,pl⟩,pr⟩,⟨⟨⟨hq,qa⟩,ql⟩,qr⟩,pq,gG⟩ := hx
  let u := a/p
  let v := (M-a)/q
  have eu : u*p=a := Nat.div_mul_cancel hp
  have ev : v*q=M-a := Nat.div_mul_cancel hq
  have hu : 0 < u := Nat.div_pos pa.le pr.pos
  have e : (u+v)*p + (q-p)*v = M := by
    rw [add_mul,eu,mul_comm (q-p),add_assoc,← mul_add, Nat.add_sub_of_le pq.le,ev]; omega
  have bound : u+v ≤ M/(P+1) := (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left _ pl).trans (by omega))
  change q-p ∈ Ioc 0 G ∧ u+v ∈ Ioc 0 (M/(P+1)) ∧ v ∈ slots M (u+v) (q-p) ∧ _
  refine ⟨mem_Ioc.mpr ⟨by omega,gG⟩,mem_Ioc.mpr ⟨Nat.add_pos_left hu _,bound⟩,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_add_of_pos_left hu),p,e⟩,e,?_,Nat.add_sub_of_le pq.le⟩
  change (u+v-v)*p=a
  rwa [Nat.add_sub_cancel]

theorem near_card (M P G : ℕ) : ((nearRows M P G).card:ℝ) ≤
    ((M/(P+1):ℕ):ℝ)*G*(1+Real.log G) := by
  let K := M/(P+1)
  let S := (Ioc 0 G).sigma fun g => (Ioc 0 K).sigma fun k => slots M k g
  have sub : Set.MapsTo (code M) (nearRows M P G) S := by
    intro x hx
    obtain ⟨a,b,c,_⟩ := decode M P G x hx
    exact mem_sigma.mpr ⟨a,mem_sigma.mpr ⟨b,c⟩⟩
  have inj : Set.InjOn (code M) (nearRows M P G) := by
    intro x hx y hy he
    have h := decode M P G x hx
    dsimp only at h
    rw [he] at h
    obtain ⟨_,b,_,e,f,t⟩ := h
    obtain ⟨_,_,_,e',f',t'⟩ := decode M P G y hy
    have ep := Nat.eq_of_mul_eq_mul_left (mem_Ioc.mp b).1 (Nat.add_right_cancel (e.trans e'.symm))
    rw [ep] at f t
    exact Prod.ext (f.symm.trans f') (Prod.ext ep (t.symm.trans t'))
  have hc : (nearRows M P G).card ≤ S.card := card_le_card_of_injOn _ sub inj
  unfold S at hc
  simp only [card_sigma] at hc
  have hc' := hc.trans (sum_le_sum (fun g _ => sum_le_sum (fun k hk => slots_bound M k g (mem_Ioc.mp hk).1)))
  apply le_trans _ (gap_average K G)
  exact_mod_cast hc'
end
end TrianglePrimitive
#print axioms TrianglePrimitive.near_card

