import TriangleNear
open Classical Finset TriangleTail
namespace TrianglePrimitive
noncomputable section
abbrev Row := ℕ × ℕ × ℕ
-- (a,p,q): p divides a and q divides M-a.
def ratioRows (M P G r b : ℕ) := ((range (M+1)) ×ˢ (range (M+1)) ×ˢ (range (M+1))).filter
  fun x : Row => x.2.1 ∈ primesAbove P x.1 ∧ x.2.2 ∈ primesAbove P (M-x.1) ∧
    b*x.2.1 < r*x.2.2 ∧ r*x.2.2 - b*x.2.1 ≤ G

def ratioCode (M r b : ℕ) (x : Row) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
  ⟨r*x.2.2-b*x.2.1, r*(x.1/x.2.1) + b*((M-x.1)/x.2.2), (M-x.1)/x.2.2⟩

theorem recoverRatio (M P G r b : ℕ) (hr : 0 < r) (hb : 0 < b) (x : Row) (hx : x ∈ ratioRows M P G r b) :
    let g := (ratioCode M r b x).1
    let k := (ratioCode M r b x).2.1
    let v := (ratioCode M r b x).2.2
    g ∈ Ioc 0 G ∧ k ∈ Ioc 0 (r*M/(P+1)) ∧ v ∈ slots (r*M) k g ∧
      k*x.2.1 + g*v = r*M ∧ (k-b*v)*x.2.1 = r*x.1 ∧ b*x.2.1+g=r*x.2.2 := by
  rcases x with ⟨a,p,q⟩
  simp only [ratioRows,mem_filter,mem_product,mem_range,primesAbove,Nat.mem_properDivisors] at hx
  obtain ⟨⟨ha,_⟩,⟨⟨⟨hp,pa⟩,pl⟩,pr⟩,⟨⟨⟨hq,qa⟩,ql⟩,qr⟩,pq,gG⟩ := hx
  let u := a/p
  let v := (M-a)/q
  have eu : u*p=a := Nat.div_mul_cancel hp
  have ev : v*q=M-a := Nat.div_mul_cancel hq
  have hu : 0 < u := Nat.div_pos pa.le pr.pos
  have hu' := Nat.mul_pos hr hu
  have hv : v ≤ b*v := Nat.le_mul_of_pos_left v hb
  have e : (r*u+b*v)*p + (r*q-b*p)*v = r*M := by
    calc
      _ = r*(u*p+v*q) := by
        rw [mul_comm (r*q-b*p),Nat.mul_sub]; have h := Nat.mul_le_mul_left v pq.le
        rw [← Nat.add_sub_assoc h]; apply Nat.sub_eq_of_eq_add; ring
      _ = _ := by rw [eu,ev,Nat.add_sub_of_le (by omega)]
  have bound : r*u+b*v ≤ r*M/(P+1) := (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left _ pl).trans (by omega))
  change r*q-b*p ∈ Ioc 0 G ∧ r*u+b*v ∈ Ioc 0 (r*M/(P+1)) ∧ v ∈ slots (r*M) (r*u+b*v) (r*q-b*p) ∧ _
  refine ⟨mem_Ioc.mpr ⟨by omega,gG⟩,mem_Ioc.mpr ⟨Nat.add_pos_left hu' _,bound⟩,
    mem_filter.mpr ⟨mem_range.mpr (hv.trans_lt (Nat.lt_add_of_pos_left hu')),p,e⟩,e,?_,Nat.add_sub_of_le pq.le⟩
  change (r*u+b*v-b*v)*p=r*a
  rw [Nat.add_sub_cancel,mul_assoc,eu]

theorem ratio_card (M P G r b : ℕ) (hr : 0 < r) (hb : 0 < b) : ((ratioRows M P G r b).card:ℝ) ≤
    ((r*M/(P+1):ℕ):ℝ)*G*(1+Real.log G) := by
  let K := r*M/(P+1)
  let S := (Ioc 0 G).sigma fun g => (Ioc 0 K).sigma fun k => slots (r*M) k g
  have sub : Set.MapsTo (ratioCode M r b) (ratioRows M P G r b) S := by
    intro x hx
    obtain ⟨a,b,c,_⟩ := recoverRatio M P G r b hr hb x hx
    exact mem_sigma.mpr ⟨a,mem_sigma.mpr ⟨b,c⟩⟩
  have inj : Set.InjOn (ratioCode M r b) (ratioRows M P G r b) := by
    intro x hx y hy he
    have h := recoverRatio M P G r b hr hb x hx
    dsimp only at h
    rw [he] at h
    obtain ⟨_,bk,_,e,f,t⟩ := h
    obtain ⟨_,_,_,e',f',t'⟩ := recoverRatio M P G r b hr hb y hy
    have ep := Nat.eq_of_mul_eq_mul_left (mem_Ioc.mp bk).1 (Nat.add_right_cancel (e.trans e'.symm))
    rw [ep] at f t
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hr (f.symm.trans f')) (Prod.ext ep (Nat.eq_of_mul_eq_mul_left hr (t.symm.trans t')))
  have hc : (ratioRows M P G r b).card ≤ S.card := card_le_card_of_injOn _ sub inj
  unfold S at hc
  simp only [card_sigma] at hc
  have hc' := hc.trans (sum_le_sum (fun g _ => sum_le_sum (fun k hk => slots_bound (r*M) k g (mem_Ioc.mp hk).1)))
  apply le_trans _ (gap_average K G)
  exact_mod_cast hc'
end
end TrianglePrimitive
#print axioms TrianglePrimitive.ratio_card


open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

def ratioSum (S : Finset ℕ) (P G r b : ℕ) (w : ℕ → Row → ℝ) :=
  ∑ M ∈ S, ∑ x ∈ ratioRows M P G r b, w M x * Real.log x.2.1 * Real.log x.2.2

theorem ratio_window (S : Finset ℕ) (T P G r b : ℕ) (w : ℕ → Row → ℝ)
    (hr : 0 < r) (hb : 0 < b) (ht : 1 ≤ T) (hg : 1 ≤ G) (hs : ∀ M ∈ S, M ≤ T)
    (hw : ∀ M ∈ S, ∀ x ∈ ratioRows M P G r b, |w M x| ≤ 1) :
    |ratioSum S P G r b w| ≤ (S.card:ℝ) * (((r:ℝ)*T)/(P+1)*G*(1+Real.log G)*Real.log T^2) := by
  have lg := Real.log_nonneg (by exact_mod_cast hg : (1:ℝ) ≤ G)
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  unfold ratioSum
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun M hm => ?_
  have div : ((r*M/(P+1):ℕ):ℝ) ≤ ((r:ℝ)*T)/(P+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (r*M) (P+1)).trans (Nat.mul_le_mul_left r (hs M hm))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ ratioRows M P G r b, Real.log T^2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨⟨_,hp,hq⟩,hp',hq',_⟩ := (show (x.1 < M+1 ∧ x.2.1 < M+1 ∧ x.2.2 < M+1) ∧
          x.2.1 ∈ primesAbove P x.1 ∧ x.2.2 ∈ primesAbove P (M-x.1) ∧ _ from by
        simpa only [ratioRows,mem_filter,mem_product,mem_range] using hx)
      have logb (d : ℕ) (hd : d.Prime) (hd' : d < M+1) : |Real.log d| ≤ Real.log T := by
        have h : (1:ℝ) ≤ d := by exact_mod_cast hd.pos
        rw [abs_of_nonneg (Real.log_nonneg h)]
        exact Real.log_le_log (by linarith) (by exact_mod_cast (Nat.le_of_lt_succ hd').trans (hs M hm))
      rw [abs_mul,abs_mul,sq]
      exact mul_le_mul (by simpa using mul_le_mul (hw M hm x hx) (logb _ (mem_filter.mp hp').2 hp) (abs_nonneg _) zero_le_one)
        (logb _ (mem_filter.mp hq').2 hq) (abs_nonneg _) lt
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (ratio_card M P G r b hr hb).trans
      gcongr

theorem ratio_budget (S : Finset ℕ) (T P G r b : ℕ) (w : ℕ → Row → ℝ)
    (hr : 0 < r) (hb : 0 < b) (ht : 1 ≤ T) (hg : 1 ≤ G) (hs : ∀ M ∈ S, M ≤ T)
    (hw : ∀ M ∈ S, ∀ x ∈ ratioRows M P G r b, |w M x| ≤ 1)
    (size : (S.card:ℝ)*r*G*(1+Real.log G)*Real.log T ≤ (P:ℝ)+1) :
    |ratioSum S P G r b w| ≤ (T:ℝ)*Real.log T := by
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  apply (ratio_window S T P G r b w hr hb ht hg hs hw).trans
  calc
    _ = ((S.card:ℝ)*r*G*(1+Real.log G)*Real.log T) * (T*Real.log T) / (P+1) := by ring
    _ ≤ ((P:ℝ)+1) * (T*Real.log T) / (P+1) := by gcongr
    _ = _ := by field_simp
end
end TrianglePrimitive
#print axioms TrianglePrimitive.ratio_budget
