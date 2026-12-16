import RelativeRH
open Finset MeasureTheory GoldbachShortInterval
noncomputable section
namespace BlueGrid
def D (i t : ℕ) : ℝ :=
  (Chebyshev.psi ↑(i+t : ℕ) - Chebyshev.psi i - t)^2

def E (δ y : ℝ) : ℝ :=
  (Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y - δ*y)^2
def cell (δ : ℝ) (i : ℕ) : ℝ :=
  ∫ y : ℝ in (i:ℝ)..((i:ℝ)+1), E δ y

lemma cell_nonneg (δ : ℝ) (i : ℕ) : 0 ≤ cell δ i := by
  exact intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _

lemma round_bound (i t : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (a : t ≤ δ*i) (b : δ*i < t + 1/4) : D i t ≤ 8 * cell δ i + 2 := by
  have pp : 0 ≤ (i:ℝ) := by positivity
  have tt : 0 ≤ (t:ℝ) := by positivity
  have mono : (∫ _y : ℝ in (i:ℝ)..((i:ℝ)+1/4), (D i t/2 - 1)) ≤
      ∫ y : ℝ in (i:ℝ)..((i:ℝ)+1/4), E δ y := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (psi_increment_sq_intervalIntegrable δ _ _)
    intro y hy
    obtain ⟨yl,yu⟩ := hy
    have z := mul_le_mul_of_nonneg_left yl hd.le
    have zz := mul_le_mul_of_nonneg_left yu hd.le
    have p : (t:ℝ) ≤ δ*y := by linarith
    have q : δ*y < t + 1/2 := by linarith
    have f0 : ⌊y⌋₊ = i := (Nat.floor_eq_iff (by linarith : 0 ≤ y)).2 ⟨yl,by linarith⟩
    have f1 : ⌊(1+δ)*y⌋₊ = i+t := by
      rw [Nat.floor_eq_iff (by linarith : 0 ≤ (1+δ)*y)]
      push_cast; constructor <;> linarith
    simp only [D,Chebyshev.psi,Nat.floor_natCast,f0,f1]
    let u := (∑ k ∈ Ioc 0 (i+t), ArithmeticFunction.vonMangoldt k) -
      ∑ k ∈ Ioc 0 i, ArithmeticFunction.vonMangoldt k
    change (u-t)^2/2-1 ≤ (u-δ*y)^2
    nlinarith [sq_nonneg (u-2*δ*y+t),mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q.le)]
  have m' : (∫ y : ℝ in (i:ℝ)..((i:ℝ)+1/4), E δ y) ≤ cell δ i := by
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (psi_increment_sq_intervalIntegrable δ _ _)
  rw [intervalIntegral.integral_const,smul_eq_mul] at mono
  linarith

def width (M j : ℕ) : ℝ := (j:ℝ)/(16*M)
def pick (M i t : ℕ) : ℕ := ⌈16*(M:ℝ)*t/i⌉₊

lemma pick_spec (M h i t : ℕ) (hm : 0 < M) (hi : i ∈ Ico M (3*M))
    (ht : t ∈ Ico (2*h) (4*h)) :
    pick M i t ∈ Ico (4*h) (64*h+1) ∧
    t ≤ width M (pick M i t)*i ∧ width M (pick M i t)*i < t+1/4 := by
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  obtain ⟨tl,tu⟩ := mem_Ico.mp ht
  have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have il' : (M:ℝ) ≤ i := by exact_mod_cast il
  have iu' : (i:ℝ) < 3*M := by exact_mod_cast iu
  have tl' : 2*(h:ℝ) ≤ t := by exact_mod_cast tl
  have tu' : (t:ℝ) < 4*h := by exact_mod_cast tu
  have a : 16*(M:ℝ)*t ≤ ↑(pick M i t)*i :=
    (div_le_iff₀ ip).mp (Nat.le_ceil _)
  have b : (pick M i t:ℝ)*i < 16*(M:ℝ)*t + i := by
    have s := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 16*(M:ℝ)*t/i)) ip
    rw [add_mul,div_mul_cancel₀ _ ip.ne',one_mul] at s
    exact s
  refine ⟨mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
  · have c : 4*(h:ℝ) ≤ (pick M i t:ℝ) := by
      apply le_of_mul_le_mul_right _ ip
      nlinarith [mul_le_mul_of_nonneg_left iu'.le (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_left tl' (Nat.cast_nonneg (α:=ℝ) M)]
    exact_mod_cast c
  · apply Nat.lt_succ_of_le
    unfold pick
    rw [Nat.ceil_le,div_le_iff₀ ip]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left il' (Nat.cast_nonneg (α:=ℝ) h),
      mul_le_mul_of_nonneg_left tu'.le (Nat.cast_nonneg (α:=ℝ) M)]
  · rw [width,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  · rw [width,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith

lemma width_bounds (M h j : ℕ) (hm : 0 < M) (hh : 0 < h)
    (small : 100000000000000*h ≤ M) (hj : j ∈ Ico (4*h) (64*h+1)) :
    0 < width M j ∧ width M j ≤ 1/10000000000000 ∧ 1 ≤ width M j*(4*M) ∧
    width M j*(4*M) ≤ 16*h := by
  obtain ⟨a,b⟩ := mem_Ico.mp hj
  have p : 0 < j := by omega
  have x : 4*(h:ℝ) ≤ j := by exact_mod_cast a
  have y : (j:ℝ) ≤ 64*h := by exact_mod_cast (show j ≤ 64*h by omega)
  have z : 100000000000000*(h:ℝ) ≤ M := by exact_mod_cast small
  have c : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have eq : width M j*(4*M) = (j:ℝ)/4 := by unfold width; field_simp; ring
  refine ⟨by unfold width; positivity,?_,by linarith,by linarith⟩
  rw [width,div_le_iff₀ (by positivity)]
  linarith

lemma pick_row (M h i : ℕ) (hm : 0 < M) (hh : 0 < h)
    (small : 100000000000000*h ≤ M) (hi : i ∈ Ico M (3*M)) :
    (∑ t ∈ Ico (2*h) (4*h), D i t) ≤
    ∑ j ∈ Ico (4*h) (64*h+1), (8*cell (width M j) i + 2) := by
  let f : ℕ → ℝ := fun j => 8*cell (width M j) i + 2
  have inj : Set.InjOn (pick M i) (↑(Ico (2*h) (4*h)) : Set ℕ) := by
    intro t ht u hu eq
    obtain ⟨_,a,b⟩ := pick_spec M h i t hm hi ht
    obtain ⟨_,c,d⟩ := pick_spec M h i u hm hi hu
    rw [eq] at a b
    by_contra e
    rcases lt_or_gt_of_ne e with r|r
    · have x : (t:ℝ)+1 ≤ u := by exact_mod_cast r
      linarith
    · have x : (u:ℝ)+1 ≤ t := by exact_mod_cast r
      linarith
  calc
    _ ≤ ∑ t ∈ Ico (2*h) (4*h), f (pick M i t) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hj,a,b⟩ := pick_spec M h i t hm hi ht
      obtain ⟨hp,hq,_⟩ := width_bounds M h _ hm hh small hj
      exact round_bound i t _ hp (by linarith) a b
    _ = ∑ j ∈ (Ico (2*h) (4*h)).image (pick M i), f j := (sum_image inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
        exact (pick_spec M h i t hm hi ht).1
      · intro j _ _
        exact add_nonneg (mul_nonneg (by norm_num) (cell_nonneg _ _)) (by norm_num)

lemma total_cell (rh : RiemannHypothesis) (M h j : ℕ)
    (large : 1100000000000000000 ≤ M) (hh : 0 < h)
    (small : 100000000000000*h ≤ M) (hj : j ∈ Ico (4*h) (64*h+1)) :
    (∑ i ∈ Ico M (3*M), cell (width M j) i) ≤
      77760000*M*h*(1+Real.log ((M:ℝ)/h))^2 := by
  let δ := width M j
  have hm : 0 < M := by omega
  have hp : 0 < (M:ℝ) := by positivity
  have huge : 1100000000000000000 ≤ (M:ℝ) := by exact_mod_cast large
  obtain ⟨hd,hu,hx,hb⟩ := width_bounds M h j hm hh small hj
  have eq : (∑ i ∈ Ico M (3*M), cell δ i) =
      ∫ y : ℝ in (M:ℝ)..(3*(M:ℝ)), E δ y := by
    have a := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a:=fun i : ℕ => (i:ℝ)) (μ:=volume) (f:=E δ) (by omega : M ≤ 3*M)
      (fun i _ => psi_increment_sq_intervalIntegrable δ _ _)
    simpa only [cell,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using a
  rw [eq]
  have c : (∫ y : ℝ in (M:ℝ)..(3*(M:ℝ)), E δ y) ≤
      ∫ y : ℝ in (4*(M:ℝ))/100..4*(M:ℝ), E δ y := by
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (psi_increment_sq_intervalIntegrable δ _ _)
  apply c.trans
  apply (RH_relative_moment rh (by linarith : 1100000000000000000 ≤ 4*(M:ℝ)) hd hu hx).trans
  have jlo : 4*(h:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
  have ll : 0 ≤ Real.log ((M:ℝ)/h) :=
    Real.log_nonneg ((one_le_div (by positivity : 0<(h:ℝ))).mpr (by exact_mod_cast (show h ≤ M by omega)))
  have l0 : 0 ≤ Real.log (2.0001 / width M j) :=
    Real.log_nonneg ((one_le_div hd).mpr (by linarith))
  have lp : Real.log (2.0001 / width M j) ≤ Real.log 9 + Real.log ((M:ℝ)/h) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ←mul_div_assoc]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hd (by positivity),width]
    field_simp
    nlinarith
  have lc : Real.log (2.0001 / width M j) ≤ 9*(1+Real.log ((M:ℝ)/h)) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  have d : 15000*width M j*(4*(M:ℝ))^2 ≤ 960000*M*h := by
    linarith [mul_le_mul_of_nonneg_right hb hp.le]
  apply (mul_le_mul d (pow_le_pow_left₀ l0 lc 2) (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem RH_octave_local (rh : RiemannHypothesis) (M h : ℕ)
    (large : 1100000000000000000 ≤ M) (hh : 0 < h)
    (small : 100000000000000*h ≤ M) :
    (∑ i ∈ Ico M (3*M), ∑ t ∈ Ico (2*h) (4*h), D i t) ≤
      61000000000*M*(h:ℝ)^2*(1+Real.log ((M:ℝ)/h))^2 := by
  have hm : 0 < M := by omega
  apply (sum_le_sum (fun i hi => pick_row M h i hm hh small hi)).trans
  rw [sum_comm]
  have ll : 0 ≤ Real.log ((M:ℝ)/h) :=
    Real.log_nonneg ((one_le_div (by positivity : 0<(h:ℝ))).mpr (by exact_mod_cast (show h ≤ M by omega)))
  have hc : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  calc
    _ ≤ ∑ _j ∈ Ico (4*h) (64*h+1), 1000000000*(M:ℝ)*h*(1+Real.log ((M:ℝ)/h))^2 := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ico,show 3*M-M=2*M by omega,nsmul_eq_mul]
      push_cast
      have b : 1 ≤ (1+Real.log ((M:ℝ)/h))^2 := one_le_pow₀ (by linarith)
      have e : (M:ℝ) ≤ M*(h:ℝ)*(1+Real.log ((M:ℝ)/h))^2 :=
        le_trans (le_mul_of_one_le_right (by positivity) hc)
          (le_mul_of_one_le_right (by positivity) b)
      linarith [total_cell rh M h j large hh small hj]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have a : ((Ico (4*h) (64*h+1)).card:ℝ) ≤ 61*h := by
        exact_mod_cast (show (Ico (4*h) (64*h+1)).card ≤ 61*h by rw [Nat.card_Ico]; omega)
      exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (le_of_eq (by ring))

end BlueGrid
#print axioms BlueGrid.pick_row
#print axioms BlueGrid.RH_octave_local

