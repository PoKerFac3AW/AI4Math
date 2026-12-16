import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

theorem p188_six_glue (p188_six_unconditional : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
    (∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
    F.card ≤ 6 → ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R) (p188_seven_or_more : let U:=Finset ℂ;let V:=Finset U;let J:=ℂ→ZMod 7;let E:=ℂ × ℂ;let l (z d:ℂ):=(Finset.range 8).image (fun i:ℕ=>z+(i:ℂ)*d);let f1 (F:V)(f:J):=∀z d:ℂ,l z d∈F→‖d‖=1→∀i:ℕ,i<8→f (z+(i:ℂ)*d)=f z+(i:ZMod 7)*(f (z+d)-f z);let m (f:J)(e:E):=f e.1=f e.2;let p (F:V)(e:E):=e.1∈F.biUnion id∧e.2∈F.biUnion id∧dist e.1 e.2=1;let k (F:V):=∃u v:J,f1 F u∧f1 F v∧∀e:E,p F e→(u e.1-u e.2)^2+(v e.1-v e.2)^2=1;let w (F:V):=∃e:E,p F e∧∀f:J,f1 F f→m f e;let h (R:U)(F:V):=∀A∈F,∃a∈A,a∈R;let t (Q:U)(F:V)(R:U):=R⊆Q∧(∀x∈R,∀y∈R,x≠y→dist x y≠1)∧h R F;∀Q:U,¬(∃u:ℂ,‖u‖=1∧∀x∈Q,∀y∈Q,dist x y=1→∃k:ℕ,0<k∧∃a b c d:ℤ,(k:ℝ)*((y-x)*u).re=(a:ℝ)+(b:ℝ)*Real.sqrt 3∧(k:ℝ)*((y-x)*u).im=(c:ℝ)+(d:ℝ)*Real.sqrt 3)→(∀x∈Q,∃z d:ℂ,‖d‖=1∧(∀i:ℕ,i<8→z+(i:ℂ)*d∈Q)∧∃i:ℕ,i<8∧z+(i:ℂ)*d=x)→¬(∃T U:U,Q=T∪U∧T.card<Q.card∧U.card<Q.card∧∀x∈T,∀y∈U,dist x y≠1)→¬(∃c:ℂ→Bool,∀p∈Q,∀q∈Q,dist p q=1→c p≠c q)→∀F:V,F.Nonempty→(∀A∈F,A⊆Q∧∃z d:ℂ,‖d‖=1∧A=l z d)→7≤F.card→(∀A∈F,∃R:U,t Q (F.erase A) R∧Disjoint R A∧(∀x∈R,∃B∈F.erase A,B∩R={x})∧4≤(R.filter (fun x=>∃a∈A,dist x a=1)).card∧(∀a∈A,∃B∈F.erase A,a∉B∧(B∩R).Nonempty∧∀x∈B∩R,dist x a=1))→¬k F→w F→(∀A∈F,∀R:U,R⊆Q→(∀x∈R,∀y∈R,dist x y≠1)→(∀E∈F.erase A,∃r∈E,r∈R)→∀a∈A,∃S:U,S⊆Q∧Disjoint S R∧(∀x∈S,∀y∈S,dist x y≠1)∧a∈S∧5≤S.card∧S.card<F.card∧∃C∈F.erase A,Disjoint C S∧∀y∈C,∃s∈S,dist y s=1)→¬(∀R:U,R⊆Q→(∀x∈R,∀y∈R,dist x y≠1)→∃T:V,∅∈T∧∀S∈T,S⊆Q∧Disjoint S R∧(∀x∈S,∀y∈S,dist x y≠1)∧S.card+(F.filter (fun B=>Disjoint B S)).card≤F.card∧∃B∈F,Disjoint B S∧(∀r∈B,r∈R→∃s∈S,dist r s=1)∧∀b∈B,(∀s∈S,dist b s≠1)→b∉R∧insert b S∈T)) : let U:=Finset ℂ;let V:=Finset U;let J:=ℂ→ZMod 7;let E:=ℂ × ℂ;let l (z d:ℂ):=(Finset.range 8).image (fun i:ℕ=>z+(i:ℂ)*d);let f1 (F:V)(f:J):=∀z d:ℂ,l z d∈F→‖d‖=1→∀i:ℕ,i<8→f (z+(i:ℂ)*d)=f z+(i:ZMod 7)*(f (z+d)-f z);let m (f:J)(e:E):=f e.1=f e.2;let p (F:V)(e:E):=e.1∈F.biUnion id∧e.2∈F.biUnion id∧dist e.1 e.2=1;let k (F:V):=∃u v:J,f1 F u∧f1 F v∧∀e:E,p F e→(u e.1-u e.2)^2+(v e.1-v e.2)^2=1;let w (F:V):=∃e:E,p F e∧∀f:J,f1 F f→m f e;let h (R:U)(F:V):=∀A∈F,∃a∈A,a∈R;let t (Q:U)(F:V)(R:U):=R⊆Q∧(∀x∈R,∀y∈R,x≠y→dist x y≠1)∧h R F;∀Q:U,¬(∃u:ℂ,‖u‖=1∧∀x∈Q,∀y∈Q,dist x y=1→∃k:ℕ,0<k∧∃a b c d:ℤ,(k:ℝ)*((y-x)*u).re=(a:ℝ)+(b:ℝ)*Real.sqrt 3∧(k:ℝ)*((y-x)*u).im=(c:ℝ)+(d:ℝ)*Real.sqrt 3)→(∀x∈Q,∃z d:ℂ,‖d‖=1∧(∀i:ℕ,i<8→z+(i:ℂ)*d∈Q)∧∃i:ℕ,i<8∧z+(i:ℂ)*d=x)→¬(∃T U:U,Q=T∪U∧T.card<Q.card∧U.card<Q.card∧∀x∈T,∀y∈U,dist x y≠1)→¬(∃c:ℂ→Bool,∀p∈Q,∀q∈Q,dist p q=1→c p≠c q)→∀F:V,F.Nonempty→(∀A∈F,A⊆Q∧∃z d:ℂ,‖d‖=1∧A=l z d)→6≤F.card→(∀A∈F,∃R:U,t Q (F.erase A) R∧Disjoint R A∧(∀x∈R,∃B∈F.erase A,B∩R={x})∧4≤(R.filter (fun x=>∃a∈A,dist x a=1)).card∧(∀a∈A,∃B∈F.erase A,a∉B∧(B∩R).Nonempty∧∀x∈B∩R,dist x a=1))→¬k F→w F→(∀A∈F,∀R:U,R⊆Q→(∀x∈R,∀y∈R,dist x y≠1)→(∀E∈F.erase A,∃r∈E,r∈R)→∀a∈A,∃S:U,S⊆Q∧Disjoint S R∧(∀x∈S,∀y∈S,dist x y≠1)∧a∈S∧5≤S.card∧S.card<F.card∧∃C∈F.erase A,Disjoint C S∧∀y∈C,∃s∈S,dist y s=1)→¬(∀R:U,R⊆Q→(∀x∈R,∀y∈R,dist x y≠1)→∃T:V,∅∈T∧∀S∈T,S⊆Q∧Disjoint S R∧(∀x∈S,∀y∈S,dist x y≠1)∧S.card+(F.filter (fun B=>Disjoint B S)).card≤F.card∧∃B∈F,Disjoint B S∧(∀r∈B,r∈R→∃s∈S,dist r s=1)∧∀b∈B,(∀s∈S,dist b s≠1)→b∉R∧insert b S∈T) :=
by
  dsimp only
  intro Q i j k l F m n o p q r s ht
  by_cases h : F.card ≤ 6
  · obtain ⟨R,hr,hi,hh⟩ := p188_six_unconditional Q F n h
    have hR : ∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1 := by
      intro x hx y hy
      by_cases e : x = y
      · simp [e]
      · exact hi x hx y hy e
    obtain ⟨T,h0,hT⟩ := ht R hr hR
    obtain ⟨_,_,_,_,B,hB,_,hblock,_⟩ := hT ∅ h0
    obtain ⟨b,hb,hbR⟩ := hh B hB
    obtain ⟨u,hu,_⟩ := hblock b hb hbR
    exact Finset.notMem_empty u hu
  · exact p188_seven_or_more Q i j k l F m n (by omega) p q r s ht
#print axioms p188_six_glue

