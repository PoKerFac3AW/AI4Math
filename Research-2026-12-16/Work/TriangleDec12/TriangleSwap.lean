import TriangleLayer
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

def density (P Q : ℕ) := ∑ d ∈ Ioc P Q, vonMangoldt d / (d:ℝ)
def piece (P Q m : ℕ) := ∑ d ∈ Ioc P Q, vonMangoldt d * hit d m

theorem piece_pos (P Q m : ℕ) : 0 ≤ piece P Q m := by
  refine sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg ?_
  unfold hit; split <;> norm_num

theorem piece_total (P Q X : ℕ) :
    (∑ i ∈ range X, piece P Q (i+1)) ≤ X * density P Q := by
  unfold piece density
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sum]
  have he := interval_hit d 0 X
  simp only [zero_add,Nat.zero_div,Nat.sub_zero] at he
  rw [he,mul_div_assoc',mul_comm (X:ℝ)]
  have hp : (0:ℝ) < d := by exact_mod_cast (Nat.zero_le P).trans_lt (mem_Ioc.mp hd).1
  rw [le_div_iff₀ hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self X d) vonMangoldt_nonneg

theorem shifted_total (P Q B X T : ℕ) (hb : B < X) (ht : X ≤ T) :
    (∑ n ∈ Icc 1 B, piece P Q (X-n)) ≤ T * density P Q := by
  apply le_trans _ (piece_total P Q T)
  let f := fun n : ℕ => X-n-1
  have hi : Set.InjOn f (↑(Icc 1 B)) := by
    intro n hn m hm he
    change n ∈ Icc 1 B at hn
    change m ∈ Icc 1 B at hm
    simp only [mem_Icc,f] at hn hm he
    omega
  have hs : (Icc 1 B).image f ⊆ range T := by
    intro i h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    simp only [mem_Icc,mem_range,f] at *
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => piece_pos _ _ _))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun n hn => ?_)
  have := (mem_Icc.mp hn).2
  rw [show f n + 1 = X-n by unfold f; omega]

def changeRow (P Q B X : ℕ) :=
  ∑ n ∈ Icc 1 B, (clean P n (X-n) - mixed P Q n (X-n))

theorem row_interval (P Q B X T : ℕ) (hp : P ≤ Q) (hb : 1 ≤ B)
    (hs : B+Q < X) (ht : X ≤ T) :
    changeRow P Q B X ∈ Set.Icc (0:ℝ) (Real.log B * (T * density P Q)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  have aux (n : ℕ) (hn : n ∈ Icc 1 B) :
      clean P n (X-n) - mixed P Q n (X-n) ∈ Set.Icc (0:ℝ) (Real.log B * piece P Q (X-n)) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hh := piece_pos P Q (X-n)
    have hm : 0 ≤ mass P n := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hu : mass P n ≤ Real.log B := by
      apply le_trans _ (Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < n) (by exact_mod_cast h2))
      rw [← vonMangoldt_sum]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro a ha
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1,by omega⟩
    unfold clean mixed unitMask
    split
    · rw [one_mul,← mul_sub,layer_eq P Q (X-n) hp (by omega)]
      exact ⟨mul_nonneg hm hh,mul_le_mul_of_nonneg_right hu hh⟩
    · rw [zero_mul,sub_zero]; exact ⟨le_rfl,mul_nonneg hl hh⟩
  refine ⟨sum_nonneg fun n hn => (aux n hn).1,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (shifted_total P Q B X T (by omega) ht) hl)
  rw [mul_sum]
  exact sum_le_sum fun n hn => (aux n hn).2

def totalChange (P Q B N h : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 B, osc (N-n) h w (fun m => clean P n m - mixed P Q n m)

theorem swap (P Q B N h : ℕ) (hs : B+Q+h < N) (w : ℕ → ℝ) :
    totalChange P Q B N h w = ∑ i ∈ range h, w i *
      (changeRow P Q B (N+i+1) - changeRow P Q B (N-(i+1))) := by
  unfold totalChange osc changeRow
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have := mem_range.mp hi
  have := (mem_Icc.mp hn).2
  dsimp only
  rw [show N-n+i+1 = N+i+1-n by omega,show N-n-(i+1) = N-(i+1)-n by omega]

theorem hybrid (P Q B N h : ℕ) (hp : P ≤ Q) (hb : 1 ≤ B) (hs : B+Q+h < N) (w : ℕ → ℝ) :
    |totalChange P Q B N h w| ≤ min
      ((Real.log B * layerCost P Q * variation w h) * ((B:ℝ) * (1+Real.log B)))
      ((∑ i ∈ range h, |w i|) * (Real.log B * (((N+h:ℕ):ℝ) * density P Q))) := by
  refine le_min (signed_layer P Q B N h hp hb hs w) ?_
  rw [swap P Q B N h hs,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have := mem_range.mp hi
  obtain ⟨a,b⟩ := row_interval P Q B (N+i+1) (N+h) hp hb (by omega) (by omega)
  obtain ⟨c,d⟩ := row_interval P Q B (N-(i+1)) (N+h) hp hb (by omega) (by omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem density_cap (P Q : ℕ) : ((P:ℝ)+1) * density P Q ≤ layerCost P Q := by
  unfold density layerCost
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : (P:ℝ)+1 ≤ d := by exact_mod_cast (show P+1 ≤ d from (mem_Ioc.mp hd).1)
  rw [mul_div_assoc',div_le_iff₀ (by linarith : (0:ℝ) < d),mul_comm]
  exact mul_le_mul_of_nonneg_left hd' vonMangoldt_nonneg

theorem band_budget (P Q B N h : ℕ) (hp : P ≤ Q) (hb : 1 ≤ B) (hs : B+Q+h < N)
    (w : ℕ → ℝ) (hw : (∑ i ∈ range h, |w i|) * layerCost P Q ≤ (P:ℝ)+1) :
    |totalChange P Q B N h w| ≤ ((N+h:ℕ):ℝ) * Real.log B := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  have hd : (∑ i ∈ range h, |w i|) * density P Q ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (P:ℝ)+1)
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (density_cap P Q) (sum_nonneg fun _ _ => abs_nonneg _)).trans hw
  apply ((hybrid P Q B N h hp hb hs w).trans (min_le_right _ _)).trans
  calc
    _ = ((∑ i ∈ range h, |w i|) * density P Q) * (((N+h:ℕ):ℝ) * Real.log B) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hd

end
end TrianglePrimitive
#print axioms TrianglePrimitive.row_interval
#print axioms TrianglePrimitive.hybrid
#print axioms TrianglePrimitive.band_budget
