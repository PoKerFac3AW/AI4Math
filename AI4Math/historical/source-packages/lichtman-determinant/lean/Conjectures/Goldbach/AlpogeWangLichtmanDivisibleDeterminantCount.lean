import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

theorem Conjectures.Goldbach.AlpogeWangLichtmanDivisibleDeterminantCount : (
by
  classical
  exact
    ∀ (G U J h T : ℕ), 0 < G → 0 < U → 0 < h →
      (∀ m ∈ Finset.Icc 1 (4*J*U), m.divisors.card ≤ T) →
      let gShell := Finset.Ico G (2*G)
      let side := Finset.Ioc U (2*U)
      let freq := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0
      let tuples := (gShell.product ((side.product side).product (freq.product freq))).filter
        (fun a =>
          let n := a.2.2.2 * (a.2.1.1 : ℤ) - a.2.2.1 * (a.2.1.2 : ℤ)
          n ≠ 0 ∧ h ∣ n.natAbs)
      (tuples.card : ℝ) ≤ 16 * (G : ℝ) * (J : ℝ)^2 * (U : ℝ)^2 * (T : ℝ) / (h : ℝ)
) := by
  classical
  intro G U J h T hG hU hh hT
  dsimp only
  let A := ℕ × ((ℕ × ℕ) × (ℤ × ℤ))
  let S := Finset.Ico G (2*G)
  let L := Finset.Ioc U (2*U)
  let F := (Finset.Icc (-(J:ℤ)) (J:ℤ)).erase 0
  let n (a : A) : ℤ := a.2.2.2*(a.2.1.1:ℤ)-a.2.2.1*(a.2.1.2:ℤ)
  let P : Finset A := (S ×ˢ ((L ×ˢ L) ×ˢ (F ×ˢ F))).filter
    (fun a => n a ≠ 0 ∧ h ∣ (n a).natAbs)
  let M := 4*J*U
  let B := (Finset.univ : Finset Bool) ×ˢ Finset.Ioc 0 (M/h)
  let V := (S ×ˢ B) ×ˢ (L ×ˢ F)
  let key (a : A) := ((a.1,(decide (n a < 0),(n a).natAbs/h)),(a.2.1.1,a.2.2.2))
  change (P.card:ℝ) ≤ _
  have hInfo (a : A) (ha : a ∈ P) :
      a.1 ∈ S ∧ a.2.1.1 ∈ L ∧ a.2.1.2 ∈ L ∧
        a.2.2.1 ∈ F ∧ a.2.2.2 ∈ F ∧ n a ≠ 0 ∧ h ∣ (n a).natAbs := by
    obtain ⟨hmain,hn,hdiv⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs,hp⟩ := Finset.mem_product.mp hmain
    obtain ⟨hl,hf⟩ := Finset.mem_product.mp hp
    exact ⟨hs,(Finset.mem_product.mp hl).1,(Finset.mem_product.mp hl).2,
      (Finset.mem_product.mp hf).1,(Finset.mem_product.mp hf).2,hn,hdiv⟩
  have hlRange (l : ℕ) (hl : l ∈ L) : 0 < l ∧ l ≤ 2*U := by
    obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ioc.mp hl
    exact ⟨by omega,hl₂⟩
  have hfreq (j : ℤ) (hj : j ∈ F) : j ≠ 0 ∧ j.natAbs ≤ J := by
    obtain ⟨hj0,hjI⟩ := Finset.mem_erase.mp hj
    have habs : |j| ≤ (J:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hjI)
    rw [Int.abs_eq_natAbs] at habs
    exact ⟨hj0,by exact_mod_cast habs⟩
  have hprod (j : ℤ) (hj : j ∈ F) (l : ℕ) (hl : l ∈ L) :
      (j*(l:ℤ)).natAbs ≤ J*(2*U) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hfreq j hj).2 (hlRange l hl).2
  have hnBound (a : A) (ha : a ∈ P) : (n a).natAbs ≤ M := by
    obtain ⟨_,hl,hl',hj,hj',_,_⟩ := hInfo a ha
    have h₁ := hprod _ hj' _ hl
    have h₂ := hprod _ hj _ hl'
    dsimp only [n]
    have h := abs_sub (a.2.2.2*(a.2.1.1:ℤ)) (a.2.2.1*(a.2.1.2:ℤ))
    simp only [Int.abs_eq_natAbs] at h
    have hi : (a.2.2.2*(a.2.1.1:ℤ)-a.2.2.1*(a.2.1.2:ℤ)).natAbs ≤
        (a.2.2.2*(a.2.1.1:ℤ)).natAbs+(a.2.2.1*(a.2.1.2:ℤ)).natAbs := by exact_mod_cast h
    exact hi.trans ((Nat.add_le_add h₁ h₂).trans_eq (by dsimp [M]; ring))
  have hmap : Set.MapsTo key P V := by
    intro a ha
    change a ∈ P at ha
    change key a ∈ V
    obtain ⟨hs,hl,_,_,hj',hn,hd⟩ := hInfo a ha
    have hna : (n a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hdivpos : 0 < (n a).natAbs/h := by
      by_contra! he
      have hz := Nat.div_mul_cancel hd
      rw [Nat.eq_zero_of_le_zero he,zero_mul] at hz
      exact hna hz.symm
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs,Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr ⟨hdivpos,Nat.div_le_div_right (hnBound a ha)⟩⟩⟩,
      Finset.mem_product.mpr ⟨hl,hj'⟩⟩
  have key_n (a b : A) (ha : a ∈ P) (hb : b ∈ P) (he : key a=key b) : n a=n b := by
    have hediv := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.1.2.2) he
    have hesign := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.1.2.1) he
    change (n a).natAbs/h=(n b).natAbs/h at hediv
    change decide (n a<0)=decide (n b<0) at hesign
    obtain ⟨_,_,_,_,_,hna,hda⟩ := hInfo a ha
    obtain ⟨_,_,_,_,_,hnb,hdb⟩ := hInfo b hb
    have habs := (Nat.div_mul_cancel hda).symm.trans
      ((congrArg (fun t : ℕ => t*h) hediv).trans (Nat.div_mul_cancel hdb))
    have heSign : n a<0 ↔ n b<0 := by simpa only [decide_eq_decide] using hesign
    rcases Int.natAbs_eq_natAbs_iff.mp habs with hsame | hopp
    · exact hsame
    · by_cases hneg : n a<0
      · have hneg' := heSign.mp hneg
        omega
      · have hneg' : ¬ n b<0 := fun h => hneg (heSign.mpr h)
        omega
  have key_prod (a b : A) (ha : a ∈ P) (hb : b ∈ P) (he : key a=key b) :
      a.2.2.1*(a.2.1.2:ℤ) = b.2.2.1*(b.2.1.2:ℤ) := by
    have hl : a.2.1.1=b.2.1.1 := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.2.1) he
    have hj : a.2.2.2=b.2.2.2 := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.2.2) he
    have hn := key_n a b ha hb he
    dsimp only [n] at hn
    rw [hl,hj] at hn
    omega
  have fiber_bound (v : (ℕ × (Bool × ℕ)) × (ℕ × ℤ)) :
      (P.filter (fun a => key a=v)).card ≤ T := by
    let W := P.filter (fun a => key a=v)
    change W.card ≤ T
    by_cases hW : W.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨a,ha⟩ := hW
    obtain ⟨haP,hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,_,hal',haj,_,_,_⟩ := hInfo a haP
    let m := (a.2.2.1*(a.2.1.2:ℤ)).natAbs
    have hlp := (hlRange _ hal').1
    have hjp := (hfreq _ haj).1
    have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr
      (mul_ne_zero hjp (by exact_mod_cast hlp.ne'))
    have hmM : m ≤ M := (hprod _ haj _ hal').trans (by dsimp only [M]; nlinarith)
    have hmT : m.divisors.card ≤ T := hT m (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm,hmM⟩)
    have hmaps : Set.MapsTo (fun b : A => b.2.1.2) W m.divisors := by
      intro b hb
      change b ∈ W at hb
      obtain ⟨hbP,hbk⟩ := Finset.mem_filter.mp hb
      have h := key_prod b a hbP haP (hbk.trans hak.symm)
      change b.2.1.2 ∈ m.divisors
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hm⟩
      refine ⟨b.2.2.1.natAbs,?_⟩
      rw [show m=(b.2.2.1*(b.2.1.2:ℤ)).natAbs by rw [h],
        Int.natAbs_mul,Int.natAbs_natCast,mul_comm]
    have hinj : (W : Set A).InjOn (fun b : A => b.2.1.2) := by
      intro b hb c hc hl'
      change b ∈ W at hb
      change c ∈ W at hc
      obtain ⟨hbP,hbk⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcP,hck⟩ := Finset.mem_filter.mp hc
      have hk := hbk.trans hck.symm
      have hg : b.1=c.1 := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.1.1) hk
      have hl : b.2.1.1=c.2.1.1 := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.2.1) hk
      have hj' : b.2.2.2=c.2.2.2 := congrArg (fun k : (ℕ × (Bool × ℕ)) × (ℕ × ℤ) => k.2.2) hk
      have he := key_prod b c hbP hcP hk
      change b.2.1.2=c.2.1.2 at hl'
      rw [hl'] at he
      have hcpos : 0 < c.2.1.2 := (hlRange _ (hInfo c hcP).2.2.1).1
      have hj : b.2.2.1=c.2.2.1 := mul_right_cancel₀ (by exact_mod_cast hcpos.ne') he
      exact Prod.ext hg (Prod.ext (Prod.ext hl hl') (Prod.ext hj hj'))
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hmT
  have hcount : P.card ≤ V.card*T := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact (Finset.sum_le_sum (fun v _ => fiber_bound v)).trans_eq (by simp)
  have hS : S.card=G := by dsimp only [S]; rw [Nat.card_Ico]; omega
  have hL : L.card=U := by dsimp only [L]; rw [Nat.card_Ioc]; omega
  have hF : F.card=2*J := by
    dsimp only [F]
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr (by constructor <;> omega)),Int.card_Icc]
    omega
  have hB : B.card=2*(M/h) := by dsimp only [B]; simp [Nat.card_Ioc]
  have hV : V.card=(G*(2*(M/h)))*(U*(2*J)) := by
    dsimp only [V]
    simp only [Finset.card_product,hS,hB,hL,hF]
  have hcountR : (P.card:ℝ) ≤ (G:ℝ)*(2*((M/h:ℕ):ℝ))*(U*(2*(J:ℝ)))*(T:ℝ) := by
    rw [hV] at hcount
    exact_mod_cast hcount
  have hdiv : ((M/h:ℕ):ℝ) ≤ (4*(J:ℝ)*U)/(h:ℝ) := by
    simpa only [M,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (m:=M) (n:=h) (α:=ℝ))
  calc
    _ ≤ (G:ℝ)*(2*((M/h:ℕ):ℝ))*(U*(2*(J:ℝ)))*(T:ℝ) := hcountR
    _ ≤ (G:ℝ)*(2*((4*(J:ℝ)*U)/(h:ℝ)))*(U*(2*(J:ℝ)))*(T:ℝ) := by gcongr
    _ = _ := by ring
