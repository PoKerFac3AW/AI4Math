theorem pm388LogRemainder (z : ℝ) (hz : 0 ≤ z) (hz2 : z ≤ 1/2) :
    z+z^2/2 ≤ -Real.log (1-z) ∧ -Real.log (1-z) ≤ z+z^2/2+z^3 ∧
    -Real.log (1-z) ≤ z+z^2 := by
  let f (x : ℝ) := -Real.log (1-x)-x-x^2/2
  let g (x : ℝ) := x^3-f x
  have hdf : ∀ x ∈ Set.Icc 0 z, HasDerivAt f (x^2/(1-x)) x := by
    intro x hx
    have hx1 : 0 < 1-x := by linarith [hx.2]
    have ha : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
      convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
      · rfl
      · norm_num
    have hb := (Real.hasDerivAt_log hx1.ne').comp x ha
    have hquad := ((hasDerivAt_id x).pow 2).div_const 2
    convert ((hb.neg.sub (hasDerivAt_id x)).sub hquad) using 1
    · funext y
      rfl
    · simp
      field_simp
      ring
  have hdg : ∀ x ∈ Set.Icc 0 z, HasDerivAt g (3*x^2-x^2/(1-x)) x := by
    intro x hx
    convert ((hasDerivAt_id x).pow 3).sub (hdf x hx) using 1
    · funext y
      rfl
    · simp
  have hfmono : MonotoneOn f (Set.Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun x hx => (hdf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdf x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Icc 0 z := interior_subset hx
    exact div_nonneg (sq_nonneg x) (by linarith [hx'.2])
  have hgmono : MonotoneOn g (Set.Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Icc 0 z := interior_subset hx
    have hx1 : 0 < 1-x := by linarith [hx'.2]
    have htemp : x^2/(1-x) ≤ 3*x^2 := by
      apply (div_le_iff₀ hx1).2
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3*(1-x) by linarith [hx'.2]) (sq_nonneg x)
      linarith
    linarith
  have hf := hfmono ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  have hg := hgmono ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  have hf' : 0≤ f z := by simpa [f] using hf
  have hg' : 0≤ g z := by simpa [g,f] using hg
  have hcube : z^3 ≤ z^2/2 := by
    have hh := mul_le_mul_of_nonneg_left hz2 (sq_nonneg z)
    nlinarith
  dsimp [g,f] at hf' hg'
  exact ⟨by linarith,by linarith,by linarith⟩

open scoped BigOperators

theorem pm388SumLogRemainder {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1/2) :
    (∑ i ∈ s, z i) + (∑ i ∈ s, (z i)^2)/2 ≤ ∑ i ∈ s, -Real.log (1-z i) ∧
    (∑ i ∈ s, -Real.log (1-z i)) ≤
      (∑ i ∈ s, z i) + (∑ i ∈ s, (z i)^2)/2 + (∑ i ∈ s, (z i)^3) ∧
    (∑ i ∈ s, -Real.log (1-z i)) ≤ (∑ i ∈ s, z i)+(∑ i ∈ s,(z i)^2) := by
  have hl : ∑ i ∈ s, (z i+(z i)^2/2) ≤ ∑ i ∈ s, -Real.log (1-z i) :=
    Finset.sum_le_sum fun i hi => (pm388LogRemainder _ (hz i hi).1 (hz i hi).2).1
  have hu : ∑ i ∈ s, -Real.log (1-z i) ≤ ∑ i ∈ s, (z i+(z i)^2/2+(z i)^3) :=
    Finset.sum_le_sum fun i hi => (pm388LogRemainder _ (hz i hi).1 (hz i hi).2).2.1
  have hlin : ∑ i ∈ s, -Real.log (1-z i) ≤ ∑ i ∈ s, (z i+(z i)^2) :=
    Finset.sum_le_sum fun i hi => (pm388LogRemainder _ (hz i hi).1 (hz i hi).2).2.2
  simp only [Finset.sum_add_distrib,← Finset.sum_div] at hl hu hlin
  exact ⟨hl,hu,hlin⟩


noncomputable def pm388Offsets : ℕ → List ℝ
  | 0 => []
  | 1 => []
  | j+2 => (((j:ℝ)+1)/2) :: pm388Offsets j

theorem pm388OffsetsMoments : ∀ j : ℕ,
    ((pm388Offsets j).map (fun u => u^2)).sum = (j:ℝ)*((j:ℝ)^2-1)/24 ∧
    ((pm388Offsets j).map (fun u => u^4)).sum =
      (j:ℝ)*((j:ℝ)^2-1)*(3*(j:ℝ)^2-7)/480
  | 0 => by norm_num [pm388Offsets]
  | 1 => by norm_num [pm388Offsets]
  | j+2 => by
    obtain ⟨h2,h4⟩ := pm388OffsetsMoments j
    simp only [pm388Offsets,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_ofNat]
    constructor
    · rw [h2]; ring
    · rw [h4]; ring

theorem pm388OffsetsLength : ∀ j : ℕ, 2*(pm388Offsets j).length ≤ j
  | 0 => by simp [pm388Offsets]
  | 1 => by simp [pm388Offsets]
  | j+2 => by
    have h := pm388OffsetsLength j
    simp only [pm388Offsets,List.length_cons]
    omega

theorem pm388OffsetsPosBound : ∀ j : ℕ, ∀ u ∈ pm388Offsets j, 0 ≤ u ∧ u ≤ (j:ℝ)/2
  | 0 => by simp [pm388Offsets]
  | 1 => by simp [pm388Offsets]
  | j+2 => by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · constructor
      · positivity
      · push_cast
        linarith
    · obtain ⟨h0,hU⟩ := pm388OffsetsPosBound j u h
      exact ⟨h0,by push_cast; linarith⟩


theorem pm388ScaledLogRemainder {ι : Type*} (s : Finset ι) (u : ι → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i ∈ s, (u i)^2*x ≤ 1/2) :
    (∑ i ∈ s,(u i)^2)*x+(∑ i ∈ s,(u i)^4)*x^2/2 ≤
      ∑ i ∈ s, -Real.log (1-(u i)^2*x) ∧
    (∑ i ∈ s, -Real.log (1-(u i)^2*x)) ≤
      (∑ i ∈ s,(u i)^2)*x+(∑ i ∈ s,(u i)^4)*x^2/2+(∑ i ∈ s,(u i)^6)*x^3 ∧
    (∑ i ∈ s, -Real.log (1-(u i)^2*x)) ≤
      (∑ i ∈ s,(u i)^2)*x+(∑ i ∈ s,(u i)^4)*x^2 := by
  have hh := pm388SumLogRemainder s (fun i => (u i)^2*x)
    (fun i hi => ⟨mul_nonneg (sq_nonneg _) hx,hz i hi⟩)
  have h2 : (∑ i ∈ s, ((u i)^2*x)^2) = (∑ i ∈ s, (u i)^4)*x^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : (∑ i ∈ s, ((u i)^2*x)^3) = (∑ i ∈ s, (u i)^6)*x^3 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2,h3,← Finset.sum_mul] at hh
  exact hh


noncomputable def pm388Centered (j : ℕ) (X : ℝ) :=
  ∏ i ∈ Finset.range j, (X+(i:ℝ)-((j:ℝ)-1)/2)

theorem pm388CenteredStep (j : ℕ) (X : ℝ) :
    pm388Centered (j+2) X =
      (X^2-(((j:ℝ)+1)/2)^2)*pm388Centered j X := by
  unfold pm388Centered
  rw [show j+2=(j+1)+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ']
  have hp : (∏ i ∈ Finset.range j, (X+((i+1:ℕ):ℝ)-(((j+1+1:ℕ):ℝ)-1)/2)) =
      ∏ i ∈ Finset.range j, (X+(i:ℝ)-((j:ℝ)-1)/2) := by
    apply Finset.prod_congr rfl
    intro i _
    push_cast
    ring
  rw [hp]
  push_cast
  ring

theorem pm388CenteredCast (a j : ℕ) :
    pm388Centered j ((a:ℝ)+((j:ℝ)+1)/2) = ((a+1).ascFactorial j : ℕ) := by
  induction j with
  | zero => simp [pm388Centered]
  | succ j ih =>
    rw [Nat.ascFactorial_succ]
    unfold pm388Centered at *
    rw [Finset.prod_range_succ]
    have hp : (∏ i ∈ Finset.range j, ((a:ℝ)+(((j+1:ℕ):ℝ)+1)/2+(i:ℝ)-((((j+1:ℕ):ℝ))-1)/2)) =
        ∏ i ∈ Finset.range j, ((a:ℝ)+((j:ℝ)+1)/2+(i:ℝ)-((j:ℝ)-1)/2) := by
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    rw [hp,ih]
    push_cast
    ring

theorem pm388CenteredPaired (j : ℕ) (X : ℝ) (hX : X ≠ 0) :
    pm388Centered j X = X^j * ((pm388Offsets j).map (fun u => 1-u^2/X^2)).prod := by
  induction j using Nat.twoStepInduction with
  | zero => simp [pm388Centered,pm388Offsets]
  | one => simp [pm388Centered,pm388Offsets]
  | more j ih _ =>
    rw [pm388CenteredStep,ih,pm388Offsets,List.map_cons,List.prod_cons,pow_add]
    field_simp


theorem pm388LogCenteredShift (j : ℕ) (X δ U : ℝ)
    (hδ : 0 ≤ δ)
    (hl : ∀ i ∈ Finset.range j, 0 < X-δ+(i:ℝ)-((j:ℝ)-1)/2)
    (hu : ∀ i ∈ Finset.range j, X+(i:ℝ)-((j:ℝ)-1)/2 ≤ U) :
    (j:ℝ)*(δ/U) ≤ Real.log (pm388Centered j X) - Real.log (pm388Centered j (X-δ)) := by
  let u (i : ℕ) : ℝ := X+(i:ℝ)-((j:ℝ)-1)/2
  let v (i : ℕ) : ℝ := X-δ+(i:ℝ)-((j:ℝ)-1)/2
  have huv : ∀ i, u i = v i + δ := by intro i; dsimp [u,v]; ring
  have hp : ∀ i ∈ Finset.range j, 0 < u i := fun i hi => by rw [huv]; exact add_pos_of_pos_of_nonneg (hl i hi) hδ
  have ht : ∀ i ∈ Finset.range j, δ/U ≤ Real.log (u i) - Real.log (v i) := by
    intro i hi
    have hv : 0 < v i := hl i hi
    have hp' := hp i hi
    have hU : u i ≤ U := hu i hi
    have hh := Real.log_le_sub_one_of_pos (div_pos hv hp')
    rw [Real.log_div hv.ne' hp'.ne'] at hh
    have he : δ/u i = 1-v i/u i := by
      rw [← div_self hp'.ne',← sub_div,show u i-v i=δ by rw [huv]; ring]
    have hdiv : δ/U ≤ δ/u i := div_le_div_of_nonneg_left hδ hp' hU
    rw [he] at hdiv
    linarith
  have hs := Finset.sum_le_sum ht
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  rw [← Real.log_prod (fun i hi => (hp i hi).ne'),
      ← Real.log_prod (fun i hi => (hl i hi).ne')] at hs
  exact hs


theorem pm388ListProdPos (L : List ℝ) (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact mul_pos (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem pm388LogCenteredPaired (j : ℕ) (X : ℝ) (hX : 0< X)
    (h : ∀ u ∈ pm388Offsets j, 0 < 1-u^2/X^2) :
    Real.log (pm388Centered j X) = (j:ℝ)*Real.log X +
      ((pm388Offsets j).map (fun u => Real.log (1-u^2/X^2))).sum := by
  let L := (pm388Offsets j).map (fun u => 1-u^2/X^2)
  have hL : ∀ x ∈ L, 0< x := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact h u hu
  rw [pm388CenteredPaired j X hX.ne']
  change Real.log (X^j * L.prod) = _
  rw [Real.log_mul (pow_ne_zero j hX.ne') (pm388ListProdPos L hL).ne',
      Real.log_pow,Real.log_list_prod (fun x hx => (hL x hx).ne')]
  simp [L,List.map_map,Function.comp_def]

theorem pm388ListLogRemainder (L : List ℝ) (x : ℝ)
    (hx : 0≤ x) (hz : ∀ u ∈ L, u^2*x≤1/2) :
    (L.map (fun u => u^2)).sum*x+(L.map (fun u => u^4)).sum*x^2/2 ≤
        (L.map (fun u => -Real.log (1-u^2*x))).sum ∧
    (L.map (fun u => -Real.log (1-u^2*x))).sum ≤
      (L.map (fun u => u^2)).sum*x+(L.map (fun u => u^4)).sum*x^2/2+
      (L.map (fun u => u^6)).sum*x^3 ∧
    (L.map (fun u => -Real.log (1-u^2*x))).sum ≤
      (L.map (fun u => u^2)).sum*x+(L.map (fun u => u^4)).sum*x^2 := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have hh := pm388LogRemainder (u^2*x) (mul_nonneg (sq_nonneg _) hx) (hz u (by simp))
    have ht := ih (fun v hv => hz v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons]
    constructor
    · calc
        _ = (u^2*x + (u^2*x)^2/2)+((L.map (fun v => v^2)).sum*x +
          (L.map (fun v => v^4)).sum*x^2/2) := by ring
        _ ≤ _ := add_le_add hh.1 ht.1
    · constructor
      · calc
          _ ≤ ((u^2*x)+(u^2*x)^2/2+(u^2*x)^3) +
            ((L.map (fun v => v^2)).sum*x + (L.map (fun v => v^4)).sum*x^2/2+
              (L.map (fun v => v^6)).sum*x^3) := add_le_add hh.2.1 ht.2.1
          _ = _ := by ring
      · calc
          _ ≤ (u^2*x+(u^2*x)^2)+((L.map (fun v => v^2)).sum*x +
            (L.map (fun v => v^4)).sum*x^2) := add_le_add hh.2.2 ht.2.2
          _ = _ := by ring


theorem pm388DoubleScalar (L α x T S Q U V W : ℝ)
    (hL : 4≤ L) (hx : 0< x) (hsmall : L^4*x≤1/10000)
    (ha0 : 0≤α) (ha : α≤ L^2) (_hs0 : 0≤ S) (hs : S≤ L^3)
    (_hq0 : 0≤ Q) (hq : Q≤ L^5) (ht : T≤ L^5)
    (hK : L^5/100≤ T/2-S-L*α^2/2)
    (hU : L*α*x+T*x^2/2≤ U ∧ U≤ L*α*x+T*x^2/2+L^7*x^3)
    (hV : 0≤ V ∧ V≤ S*x^2*(1+4*α*x)+4*Q*x^4)
    (hW : L*α*x≤ W ∧ W≤ L*α*x+L*α^2*x^2/2+L*α^3*x^3) :
    0< U-V-W ∧ U-V-W < (L*x)/12 := by
  have hL0 : 0< L := by linarith
  have hL1 : 1≤ L := by linarith
  have hLe (a b : ℕ) (h : a≤ b) : L^a≤ L^b := pow_le_pow_right₀ hL1 h
  have hsmall2 : L^2*x≤1/10000 :=
    (mul_le_mul_of_nonneg_right (hLe 2 4 (by decide)) hx.le).trans hsmall
  have hx1 : x≤1 := by
    have h := (mul_le_mul_of_nonneg_right (hLe 0 4 (by decide)) hx.le).trans hsmall
    norm_num at h
    linarith
  have hErr1 : L*α^3≤ L^7 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha 3) hL0.le
    convert h using 1
    · rw [← pow_mul]
      norm_num
      rw [pow_succ']
  have hErr2 : S*α≤ L^7 := by
    calc
      _ ≤ L^3*L^2 := mul_le_mul hs ha ha0 (by positivity)
      _ = L^5 := by ring
      _ ≤ _ := hLe 5 7 (by decide)
  have hErr3 : Q*x≤ L^7 := by
    calc
      _ ≤ L^5*1 := mul_le_mul hq hx1 hx.le (by positivity)
      _ = L^5 := by ring
      _ ≤ _ := hLe 5 7 (by decide)
  have hErr : L*α^3+4*S*α+4*Q*x ≤ 9*L^7 := by linarith
  have hErr' := mul_le_mul_of_nonneg_right hErr (show 0≤ x^3 by positivity)
  have hK' := mul_le_mul_of_nonneg_right hK (sq_nonneg x)
  have hpush := mul_le_mul_of_nonneg_left hsmall2 (show 0≤9*L^5 by positivity)
  have hpos : 0 < L^5/100 - 9*L^7*x := by
    have hP : 0< L^5 := by positivity
    nlinarith
  have hpos' : 0 < (L^5/100 - 9*L^7*x)*x^2 := mul_pos hpos (by positivity)
  have hlt : L^6*x^2 ≤ 1/10000 := by
    calc
      _ ≤ L^8*x^2 := mul_le_mul_of_nonneg_right (hLe 6 8 (by decide)) (sq_nonneg x)
      _ = (L^4*x)^2 := by ring
      _ ≤ (1/10000:ℝ)^2 := pow_le_pow_left₀ (by positivity) hsmall 2
      _ ≤ _ := by norm_num
  have hdiff : L^4*x/2+L^6*x^2 < 1/12 := by linarith
  have htop := mul_lt_mul_of_pos_left hdiff (mul_pos hL0 hx)
  have hTx := mul_le_mul_of_nonneg_right ht (sq_nonneg x)
  exact ⟨by nlinarith [hU.1,hV.2,hW.2],by nlinarith [hU.2,hV.1,hW.1]⟩


theorem pm388ShortScale (w x : ℝ) (hw : 0≤ w) (hw4 : w≤1/4) (_hx : 0≤ x) :
    let y := x^2/(1-w)^2
    0≤ y ∧ y ≤ x^2*(1+4*w) ∧ y^2 ≤ 4*x^4 := by
  dsimp
  have hpos : 0<1-w := by linarith
  have hp2 : 0<(1-w)^2 := pow_pos hpos 2
  have hfac : 1≤(1+4*w)*(1-w)^2 := by
    have heq : (1+4*w)*(1-w)^2-1=w*(2-7*w+4*w^2) := by ring
    have hn : 0≤ w*(2-7*w+4*w^2) := mul_nonneg hw (by nlinarith [sq_nonneg w])
    linarith
  have hA := mul_le_mul_of_nonneg_left hfac (sq_nonneg x)
  have hmain : x^2/(1-w)^2≤ x^2*(1+4*w) := by
    apply (div_le_iff₀ hp2).2
    simpa only [mul_one,mul_assoc] using hA
  have h2x : x^2/(1-w)^2≤2*x^2 := by
    have h2 := mul_le_mul_of_nonneg_left (show 1+4*w≤2 by linarith) (sq_nonneg x)
    exact hmain.trans (by simpa only [mul_comm (x^2) 2] using h2)
  have h0 : 0≤ x^2/(1-w)^2 := by positivity
  refine ⟨h0,hmain,?_⟩
  have hsq := pow_le_pow_left₀ h0 h2x 2
  convert hsq using 1
  ring

theorem pm388ListPowerBound (s : List ℝ) (M : ℝ) (n : ℕ)
    (_hM : 0≤ M) (h : ∀ a ∈ s, 0≤ a ∧ a≤ M) :
    (s.map fun a => a^n).sum ≤ (s.length:ℝ)*M^n := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha0,ha⟩ := h a (by simp)
    have hi := ih (fun b hb => h b (by simp [hb]))
    have hsum := add_le_add (pow_le_pow_left₀ ha0 ha n) hi
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm] using hsum

theorem pm388OffsetsPowerBound (j l n : ℕ) (h : j≤2*l) :
    ((pm388Offsets j).map fun u => u^n).sum ≤ (l:ℝ)^(n+1) := by
  have hj' : (j:ℝ)≤2*(l:ℝ) := by exact_mod_cast h
  have hb : ∀ u ∈ pm388Offsets j, 0≤ u ∧ u≤(l:ℝ) := by
    intro u hu
    obtain ⟨h0,hU⟩ := pm388OffsetsPosBound j u hu
    exact ⟨h0,by linarith⟩
  have hl : (pm388Offsets j).length≤ l := by
    have hh := pm388OffsetsLength j
    omega
  have hl' : ((pm388Offsets j).length:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  rw [pow_succ']
  exact (pm388ListPowerBound _ _ _ (by positivity) hb).trans
    (mul_le_mul_of_nonneg_right hl' (by positivity))


theorem pm388DoubleLattice (a b l : ℕ) :
    let A : ℝ := (a:ℝ) + l + 1/2
    let B : ℝ := (b:ℝ) + ((l:ℝ)+1)/2
    let α : ℝ := (4*(l:ℝ)^2-1)/12
    ¬ (α < A^2-B ∧ A^2-B < α+1/6) := by
  dsimp
  rintro ⟨hlo,hhi⟩
  let z : ℤ := (a:ℤ)+l
  let N : ℤ := 6*z^2+6*z-6*(b:ℤ)-3*(l:ℤ)-1-2*(l:ℤ)^2
  have hN : (N:ℝ) = 6*(((a:ℝ)+l+1/2)^2 - ((b:ℝ)+((l:ℝ)+1)/2) - (4*(l:ℝ)^2-1)/12) := by
    dsimp [N,z]
    push_cast
    ring
  have hp : (0:ℝ) < (N:ℝ) := by rw [hN]; linarith
  have hlt : (N:ℝ) < 1 := by rw [hN]; linarith
  have hp' : (0:ℤ) < N := by exact_mod_cast hp
  have hlt' : N < (1:ℤ) := by exact_mod_cast hlt
  omega

theorem pm388DoublePow (n : ℕ) : 101*(131+4*n)^2 ≤ 2^(30+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : 101*(131+4*(n+1))^2 ≤ 2*(101*(131+4*n)^2) := by
      nlinarith [Nat.zero_le (n*n)]
    have hr := hstep.trans (Nat.mul_le_mul_left 2 ih)
    simpa only [Nat.succ_eq_add_one,← Nat.add_assoc,pow_succ,mul_comm] using hr

theorem pm388DoubleCenterThreshold (a l : ℕ) (hl : 128 ≤ l)
    (hlog : l ≤ 4*(Nat.log 2 (a+(l+l))+2)+1) :
    (100:ℝ)*(l:ℝ)^2 ≤ (a:ℝ)+(l:ℝ)+1/2 := by
  let j := l/4
  let t := a+(l+l)
  let r := Nat.log 2 t
  have hj : 32≤ j := by dsimp [j]; omega
  have hl' : l≤4*j+3 := by dsimp [j]; omega
  have hjr : j-2≤ r := by
    change l≤4*(r+2)+1 at hlog
    dsimp [j]
    omega
  have h101 : 101*(4*j+3)^2 ≤ 2^(j-2) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
    rw [show j=32+n from hn, show 32+n-2=30+n by omega]
    convert pm388DoublePow n using 1
    ring
  have ht : 2^r≤ t := Nat.pow_log_le_self _ (by dsimp [t]; omega)
  have hp : 101*l^2≤ t :=
    (Nat.mul_le_mul_left 101 (Nat.pow_le_pow_left hl' 2)).trans
      (h101.trans ((Nat.pow_le_pow_right (by decide) hjr).trans ht))
  have hpr : (101:ℝ)*(l:ℝ)^2≤(a:ℝ)+((l:ℝ)+(l:ℝ)) := by
    dsimp [t] at hp
    exact_mod_cast hp
  have h1 : (1:ℝ) ≤ (l:ℝ) := by exact_mod_cast (show 1≤ l by omega)
  have hsl : (l:ℝ) ≤ (l:ℝ)^2 := by nlinarith
  linarith

theorem pm388DoubleCoef (L : ℝ) (hL : 4≤ L) :
    let α := (4*L^2-1)/12
    let T := L*(4*L^2-1)*(12*L^2-7)/240
    let S := L*(L^2-1)/24
    T/2-S-L*α^2/2 = L*(L^2-1)*(16*L^2-19)/360 ∧
      L^5/100 ≤ T/2-S-L*α^2/2 := by
  dsimp
  have hEq : L*(4*L^2-1)*(12*L^2-7)/240/2 - L*(L^2-1)/24 -
      L*((4*L^2-1)/12)^2/2 = L*(L^2-1)*(16*L^2-19)/360 := by ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have h1 : 3/4*L^2 ≤ L^2-1 := by nlinarith
  have h2 : 14*L^2 ≤ 16*L^2-19 := by nlinarith
  have h3 : (3/4*L^2)*(14*L^2) ≤ (L^2-1)*(16*L^2-19) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ L by linarith)
  have h5 : 0 ≤ L^5 := by positivity
  nlinarith

theorem pm388DoubleEndpointFromRootBracket
    (hRoot : ∀ a b l : ℕ, 3 < l → a+(l+l) ≤ b →
      (100:ℝ)*(l:ℝ)^2 ≤ (a:ℝ)+(l:ℝ)+1/2 →
      (b+1).ascFactorial l = (a+1).ascFactorial (l+l) →
      let A : ℝ := (a:ℝ)+l+1/2
      let B : ℝ := (b:ℝ)+((l:ℝ)+1)/2
      let α : ℝ := (4*(l:ℝ)^2-1)/12
      α < A^2-B ∧ A^2-B < α+1/6)
    (a b l : ℕ) (hl : 3 < l) (hsep : a+(l+l) ≤ b)
    (hlog : l ≤ 4*(Nat.log 2 (a+(l+l))+2)+1)
    (heq : (b+1).ascFactorial l = (a+1).ascFactorial (l+l)) :
    l ≤ 127 := by
  by_contra! hn
  have hcenter := pm388DoubleCenterThreshold a l (by omega) hlog
  exact pm388DoubleLattice a b l (hRoot a b l hl hsep hcenter heq)


set_option maxHeartbeats 400000 in
theorem pm388DoubleAtCenter (l : ℕ) (A : ℝ) (hl : 4≤ l)
    (hA : 100*(l:ℝ)^2≤ A) :
    let α := (4*(l:ℝ)^2-1)/12
    let B := A^2-α
    let F := Real.log (pm388Centered l B)-Real.log (pm388Centered (2*l) A)
    0< F ∧ F<(l:ℝ)/(12*A^2) := by
  dsimp
  let L : ℝ := l
  let α := (4*L^2-1)/12
  let B := A^2-α
  let x := 1/A^2
  let z := α*x
  let y := x^2/(1-z)^2
  let S := L*(L^2-1)/24
  let T := L*(4*L^2-1)*(12*L^2-7)/240
  let Q := L*(L^2-1)*(3*L^2-7)/480
  let U := ((pm388Offsets (2*l)).map fun u => -Real.log (1-u^2*x)).sum
  let V := ((pm388Offsets l).map fun u => -Real.log (1-u^2*y)).sum
  let W := L*(-Real.log (1-z))
  have hL : 4≤ L := by dsimp [L]; exact_mod_cast hl
  have hL0 : 0< L := by linarith
  have hA0 : 0< A := lt_of_lt_of_le (by positivity : 0<100*L^2) hA
  have hx : 0< x := by dsimp [x]; positivity
  have hX : L^4*x≤1/10000 := by
    dsimp [x]
    rw [mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos hA0)).2
    have ht := pow_le_pow_left₀ (by positivity : 0≤100*L^2) hA 2
    nlinarith
  have hLpow : L^2 ≤ L^4 := pow_le_pow_right₀ (by linarith) (by decide)
  have hX2 := (mul_le_mul_of_nonneg_right hLpow hx.le).trans hX
  have hX1 : x≤1 := by
    have hp : (1:ℝ)≤ L^2 := by nlinarith
    have hc := (mul_le_mul_of_nonneg_right hp hx.le).trans hX2
    linarith
  have hα0 : 0≤α := by dsimp [α]; nlinarith
  have hα : α≤ L^2 := by dsimp [α]; nlinarith
  have hz0 : 0≤ z := mul_nonneg hα0 hx.le
  have hz25 : z≤1/4 := by
    have h1 := (mul_le_mul_of_nonneg_right hα hx.le).trans hX2
    change α*x ≤ 1/4
    linarith
  have hz1 : 0<1-z := by linarith
  have hy := pm388ShortScale z x hz0 hz25 hx.le
  change 0≤ y ∧ y≤ x^2*(1+4*z) ∧ y^2≤4*x^4 at hy
  have hys : y≤2*x := by
    calc
      y ≤ x^2*(1+4*z) := hy.2.1
      _ ≤ x^2*2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
      _ ≤ 2*x := by nlinarith [mul_le_mul_of_nonneg_left hX1 hx.le]
  have hu : ∀ u∈pm388Offsets (2*l),u^2*x≤1/2 := by
    intro u hu
    obtain ⟨h0,hb⟩ := pm388OffsetsPosBound _ u hu
    have h' : u≤ L := by push_cast at hb; linarith
    have hc := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h' 2) hx.le).trans hX2
    linarith
  have hv : ∀ v∈pm388Offsets l,v^2*y≤1/2 := by
    intro v hv
    obtain ⟨h0,hb⟩ := pm388OffsetsPosBound _ v hv
    have h' : v≤ L := by linarith
    have hc := mul_le_mul (pow_le_pow_left₀ h0 h' 2) hys hy.1 (by positivity)
    nlinarith
  have hLong := pm388ListLogRemainder _ x hx.le hu
  have hShort := pm388ListLogRemainder _ y hy.1 hv
  obtain ⟨hSL,hTL⟩ := pm388OffsetsMoments (2*l)
  obtain ⟨hSS,hTS⟩ := pm388OffsetsMoments l
  have hSL' : ((pm388Offsets (2*l)).map fun u => u^2).sum = L*α := by
    rw [hSL]
    dsimp [L,α]
    push_cast
    ring
  have hTL' : ((pm388Offsets (2*l)).map fun u => u^4).sum = T := by
    rw [hTL]
    dsimp [L,T]
    push_cast
    ring
  change ((pm388Offsets l).map fun u => u^2).sum = S at hSS
  change ((pm388Offsets l).map fun u => u^4).sum = Q at hTS
  rw [hSL',hTL'] at hLong
  rw [hSS,hTS] at hShort
  have hS0 : 0≤ S := by dsimp [S]; exact div_nonneg (mul_nonneg hL0.le (by nlinarith)) (by norm_num)
  have hQ0 : 0≤ Q := by dsimp [Q]; exact div_nonneg (mul_nonneg (mul_nonneg hL0.le (by nlinarith)) (by nlinarith)) (by norm_num)
  have hS : S≤ L^3 := by rw [←hSS]; exact pm388OffsetsPowerBound l l 2 (by omega)
  have hT : T≤ L^5 := by rw [←hTL']; exact pm388OffsetsPowerBound (2*l) l 4 (by omega)
  have hQ : Q≤ L^5 := by rw [←hTS]; exact pm388OffsetsPowerBound l l 4 (by omega)
  have h6 : (((pm388Offsets (2*l)).map fun u => u^6).sum)≤ L^7 := pm388OffsetsPowerBound (2*l) l 6 le_rfl
  have hU : L*α*x+T*x^2/2≤ U ∧ U≤ L*α*x+T*x^2/2+L^7*x^3 := by
    refine ⟨hLong.1,hLong.2.1.trans ?_⟩
    have hc := mul_le_mul_of_nonneg_right h6 (show 0≤ x^3 by positivity)
    linarith
  have hV : 0≤ V ∧ V≤ S*x^2*(1+4*α*x)+4*Q*x^4 := by
    refine ⟨?_,?_⟩
    · have hh := hShort.1
      change S*y+Q*y^2/2≤ V at hh
      exact (by positivity : 0≤ S*y+Q*y^2/2).trans hh
    · have hh := hShort.2.2
      change V≤ S*y+Q*y^2 at hh
      have h1 := mul_le_mul_of_nonneg_left hy.2.1 hS0
      have h2 := mul_le_mul_of_nonneg_left hy.2.2 hQ0
      change S*y≤ S*(x^2*(1+4*(α*x))) at h1
      linarith
  have hW : L*α*x≤ W ∧ W≤ L*α*x+L*α^2*x^2/2+L*α^3*x^3 := by
    have hh := pm388LogRemainder z hz0 (by linarith)
    have hl' := mul_le_mul_of_nonneg_left hh.1 hL0.le
    have hu' := mul_le_mul_of_nonneg_left hh.2.1 hL0.le
    have hh0 : 0≤ L*z^2/2 := div_nonneg (mul_nonneg hL0.le (sq_nonneg z)) (by norm_num)
    dsimp only [W,z] at hl' hu' hh0 ⊢
    constructor
    · linarith only [hl',hh0]
    · linarith only [hu']
  have hK : L^5/100≤ T/2-S-L*α^2/2 := (pm388DoubleCoef L hL).2
  have hSc := pm388DoubleScalar L α x T S Q U V W hL hx hX hα0 hα hS0 hS hQ0 hQ hT hK hU hV hW
  have hBA : B=A^2*(1-z) := by
    dsimp only [B,z,x]
    field_simp
  have hB : 0< B := by rw [hBA]; positivity
  have hyinv : y=1/B^2 := by
    rw [hBA]
    dsimp only [y,x]
    field_simp
  have hLp := pm388LogCenteredPaired (2*l) A hA0 (fun u hu' => by
    have hb := hu u hu'
    simp only [x,mul_one_div] at hb
    linarith)
  have hSp := pm388LogCenteredPaired l B hB (fun u hu' => by
    have hb := hv u hu'
    rw [hyinv,mul_one_div] at hb
    linarith)
  have hlogB : Real.log B=2*Real.log A+Real.log (1-z) := by
    rw [hBA,Real.log_mul (pow_ne_zero _ hA0.ne') hz1.ne',Real.log_pow]
    norm_num
  have hSum : ∀ M : List ℝ, ∀ f : ℝ→ℝ, (M.map (fun u => -f u)).sum = -(M.map f).sum := by
    intro M f
    induction M with
    | nil => simp
    | cons u M ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]
  have hUeq : U = -((pm388Offsets (2*l)).map (fun u => Real.log (1-u^2/A^2))).sum := by
    dsimp only [U,x]
    simp_rw [mul_one_div]
    exact hSum _ _
  have hVeq : V = -((pm388Offsets l).map (fun u => Real.log (1-u^2/B^2))).sum := by
    dsimp only [V]
    simp_rw [hyinv,mul_one_div]
    exact hSum _ _
  have hF : Real.log (pm388Centered l B)-Real.log (pm388Centered (2*l) A)=U-V-W := by
    rw [hLp,hSp,hUeq,hVeq,hlogB]
    dsimp only [L,W]
    push_cast
    ring
  change 0 < Real.log (pm388Centered l B)-Real.log (pm388Centered (2*l) A) ∧
    Real.log (pm388Centered l B)-Real.log (pm388Centered (2*l) A)< L/(12*A^2)
  rw [hF,show L/(12*A^2)=L*x/12 by dsimp [x]; ring]
  exact hSc


theorem pm388LogCenteredMono (j : ℕ) (X Y : ℝ) (hXY : X≤ Y)
    (hX : ∀ i ∈ Finset.range j,0< X+(i:ℝ)-((j:ℝ)-1)/2) :
    Real.log (pm388Centered j X) ≤ Real.log (pm388Centered j Y) := by
  have hY : ∀ i ∈ Finset.range j,0< Y+(i:ℝ)-((j:ℝ)-1)/2 :=
    fun i hi => (hX i hi).trans_le (by linarith)
  unfold pm388Centered
  rw [Real.log_prod (fun i hi => (hX i hi).ne'), Real.log_prod (fun i hi => (hY i hi).ne')]
  exact Finset.sum_le_sum fun i hi => Real.log_le_log (hX i hi) (by linarith)

theorem pm388DoubleRootBracket :
    ∀ a b l : ℕ, 3< l → a+(l+l)≤ b →
    (100:ℝ)*(l:ℝ)^2≤(a:ℝ)+(l:ℝ)+1/2 →
    (b+1).ascFactorial l = (a+1).ascFactorial (l+l) →
    let A : ℝ := (a:ℝ)+l+1/2
    let B : ℝ := (b:ℝ)+((l:ℝ)+1)/2
    let α : ℝ := (4*(l:ℝ)^2-1)/12
    α< A^2-B ∧ A^2-B<α+1/6 := by
  intro a b l hl _ hA heq
  dsimp
  let A : ℝ := (a:ℝ)+l+1/2
  let B : ℝ := (b:ℝ)+((l:ℝ)+1)/2
  let L : ℝ := l
  let α := (4*L^2-1)/12
  let C := A^2-α
  have hL : 4≤ L := by dsimp [L]; exact_mod_cast (show 4≤ l by omega)
  have hL0 : 0< L := by linarith
  have hA' : 100*L^2≤ A := hA
  have hA0 : 0< A := lt_of_lt_of_le (by positivity : 0<100*L^2) hA'
  have hA2 : L^2+L+1≤ A^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤100*L^2) hA' 2
    have hLL : L^2≤ L^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have hα : 0≤α ∧ α≤ L^2 := by dsimp [α]; constructor <;> nlinarith
  have hpos : ∀ i∈Finset.range l,0< C-1/6+(i:ℝ)-((l:ℝ)-1)/2 := by
    intro i _
    have ih : (0:ℝ)≤ i := by positivity
    change 0< A^2-α-1/6+(i:ℝ)-(L-1)/2
    linarith [hα.2]
  have hup : ∀ i∈Finset.range l,C+(i:ℝ)-((l:ℝ)-1)/2≤2*A^2 := by
    intro i hi
    have hi' : (i:ℝ)≤ L := by
      dsimp [L]
      exact_mod_cast (Finset.mem_range.mp hi).le
    change A^2-α+(i:ℝ)-(L-1)/2≤2*A^2
    nlinarith [hα.1]
  have hbpos : ∀ i∈Finset.range l,0< B+(i:ℝ)-((l:ℝ)-1)/2 := by
    intro i _
    dsimp only [B]
    have hb : (0:ℝ)≤ b := by positivity
    have hi : (0:ℝ)≤ i := by positivity
    linarith
  have hAcast : pm388Centered (2*l) A = ((a+1).ascFactorial (l+l) : ℕ) := by
    rw [two_mul]
    have hh : A=(a:ℝ)+(((l+l:ℕ):ℝ)+1)/2 := by dsimp [A]; push_cast; ring
    rw [hh,pm388CenteredCast]
  have hBcast : pm388Centered l B = ((b+1).ascFactorial l : ℕ) := pm388CenteredCast b l
  have hLB : Real.log (pm388Centered l B)=Real.log (pm388Centered (2*l) A) := by
    rw [hAcast,hBcast,heq]
  have hc := pm388DoubleAtCenter l A (by omega) hA'
  change 0 < Real.log (pm388Centered l C)-Real.log (pm388Centered (2*l) A) ∧
      Real.log (pm388Centered l C)-Real.log (pm388Centered (2*l) A) < L/(12*A^2) at hc
  have hshift := pm388LogCenteredShift l C (1/6) (2*A^2) (by norm_num) hpos hup
  change L*((1/6)/(2*A^2))≤ Real.log (pm388Centered l C)-Real.log (pm388Centered l (C-1/6)) at hshift
  rw [show (1:ℝ)/6/(2*A^2)=1/(12*A^2) by ring, mul_one_div] at hshift
  have hlo : C-1/6< B := by
    by_contra! hn
    have hm := pm388LogCenteredMono l B (C-1/6) hn hbpos
    linarith [hc.2]
  have hhi : B< C := by
    by_contra! hn
    have hcp : ∀ i∈Finset.range l,0< C+(i:ℝ)-((l:ℝ)-1)/2 := by
      intro i hi
      linarith [hpos i hi]
    have hm := pm388LogCenteredMono l C B hn hcp
    linarith [hc.1]
  change α< A^2-B ∧ A^2-B<α+1/6
  dsimp only [C] at hlo hhi
  exact ⟨by linarith,by linarith⟩

theorem pm388DoubleEndpoint (a b l : ℕ) (hl : 3< l) (hsep : a+(l+l)≤ b)
    (hlog : l≤4*(Nat.log 2 (a+(l+l))+2)+1)
    (heq : (b+1).ascFactorial l = (a+1).ascFactorial (l+l)) :
    l≤127 :=
  pm388DoubleEndpointFromRootBracket pm388DoubleRootBracket a b l hl hsep hlog heq
