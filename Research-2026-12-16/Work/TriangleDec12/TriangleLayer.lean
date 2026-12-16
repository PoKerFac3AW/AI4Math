import TriangleOdd
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

def hit (q x : ℕ) : ℝ := if q ∣ x then 1 else 0

theorem interval_hit (q a h : ℕ) :
    (∑ i ∈ range h, hit q (a+i+1)) = (((a+h)/q-a/q:ℕ):ℝ) := by
  have pre (x : ℕ) : (∑ i ∈ range x, hit q (i+1)) = ((x/q:ℕ):ℝ) := by
    unfold hit
    rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_one]
  have ht := sum_range_add (fun i => hit q (i+1)) a h
  rw [pre,pre] at ht
  rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a h))]
  exact (sub_eq_iff_eq_add'.mpr ht).symm

theorem odd_hit (q N h : ℕ) (hq : 0 < q) (hh : h < N) :
    |∑ i ∈ range h, (hit q (N+i+1) - hit q (N-(i+1)))| ≤ 1 := by
  have he : (∑ i ∈ range h, hit q (N-(i+1))) =
      ∑ i ∈ range h, hit q (N-h-1+i+1) := by
    rw [← sum_range_reflect (fun i => hit q (N-(i+1))) h]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1; omega
  rw [sum_sub_distrib,he,interval_hit,interval_hit,abs_le]
  have ha := floor_error N h q hq
  have hb := floor_error (N-h-1) h q hq
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show (N-h-1+h)/q-(N-h-1)/q ≤ (N+h)/q-N/q+1 by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (N+h)/q-N/q ≤ 1+((N-h-1+h)/q-(N-h-1)/q) by omega)

def osc (N h : ℕ) (w f : ℕ → ℝ) :=
  ∑ i ∈ range h, w i * (f (N+i+1) - f (N-(i+1)))

theorem hit_bound (q N h : ℕ) (hq : 0 < q) (hh : h < N) (w : ℕ → ℝ) :
    |osc N h w (hit q)| ≤ variation w h := by
  have eq := sum_range_by_parts w (fun i => hit q (N+i+1) - hit q (N-(i+1))) h
  simp only [smul_eq_mul] at eq
  rw [osc,eq,variation]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (odd_hit q N h hq hh)
  · apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    have := mem_range.mp hi
    exact mul_le_of_le_one_right (abs_nonneg _) (odd_hit q N (i+1) hq (by omega))

theorem restrict_hit (n d x : ℕ) (hn : 0 < n) :
    unitMask n x * hit d x = ∑ e ∈ n.divisors, (moebius e : ℝ) * hit (Nat.lcm e d) x := by
  have he : n.divisors = (Icc 1 n).filter (· ∣ n) := by
    ext e
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩,
      fun h => ⟨h.2,hn.ne'⟩⟩
  rw [unitMask,← mob n x n hn le_rfl,sum_mul,he,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [hit,Nat.lcm_dvd_iff]
  by_cases a : e ∣ n <;> by_cases b : e ∣ x <;> by_cases c : d ∣ x <;> simp [a,b,c]

theorem osc_sum (N h : ℕ) (w : ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    osc N h w (fun x => ∑ d ∈ s, c d * f d x) = ∑ d ∈ s, c d * osc N h w (f d) := by
  unfold osc
  simp only [← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  ring

theorem coprime_hit (n d N h : ℕ) (hn : 0 < n) (hd : 0 < d) (hh : h < N) (w : ℕ → ℝ) :
    |osc N h w (fun x => unitMask n x * hit d x)| ≤ (n.divisors.card:ℝ) * variation w h := by
  simp_rw [restrict_hit n d _ hn]
  rw [osc_sum N h w n.divisors (fun e => (moebius e : ℝ)) (fun e => hit (Nat.lcm e d))]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  have hp := Nat.lcm_pos (Nat.pos_of_mem_divisors he) hd
  apply le_trans _ (hit_bound _ N h hp hh w)
  apply mul_le_of_le_one_left (abs_nonneg _)
  rcases moebius_eq_or e with eq|eq|eq <;> simp [eq]

def layerCost (P Q : ℕ) := ∑ d ∈ Ioc P Q, vonMangoldt d

theorem layer_eq (P Q x : ℕ) (hp : P ≤ Q) (hx : Q < x) :
    mass P x - mass Q x = ∑ d ∈ Ioc P Q, vonMangoldt d * hit d x := by
  have he : ((labels P x).filter (fun d => d ≤ Q)) = (Ioc P Q).filter (· ∣ x) := by
    ext d
    simp only [labels,mem_filter,Nat.mem_properDivisors,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1.1⟩,fun h => ⟨⟨⟨h.2,h.1.2.trans_lt hx⟩,h.1.1⟩,h.1.2⟩⟩
  have hf : ((labels P x).filter (fun d => ¬d ≤ Q)) = labels Q x := by
    ext d
    simp only [labels,mem_filter,not_le]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hp.trans_lt h.2⟩,h.2⟩⟩
  unfold mass
  rw [← sum_filter_add_sum_filter_not (labels P x) (fun d => d ≤ Q),he,hf,add_sub_cancel_right,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ∣ x <;> simp [hit,h]

def mixed (P Q n m : ℕ) := unitMask n m * (mass P n * mass Q m)

theorem row_layer (P Q n M h : ℕ) (hp : P ≤ Q) (hn : 0 < n) (hs : Q+h < M) (w : ℕ → ℝ) :
    |osc M h w (fun m => clean P n m - mixed P Q n m)| ≤
      |mass P n| * (layerCost P Q * ((n.divisors.card:ℝ) * variation w h)) := by
  let F := fun d m => unitMask n m * hit d m
  have he (m : ℕ) (hm : Q < m) : clean P n m - mixed P Q n m =
      mass P n * ∑ d ∈ Ioc P Q, vonMangoldt d * F d m := by
    have ht : (∑ d ∈ Ioc P Q, vonMangoldt d * F d m) = unitMask n m * (mass P m - mass Q m) := by
      rw [layer_eq P Q m hp hm,mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    rw [ht]
    unfold clean mixed unitMask
    split <;> ring
  have heq : osc M h w (fun m => clean P n m - mixed P Q n m) =
      mass P n * osc M h w (fun m => ∑ d ∈ Ioc P Q, vonMangoldt d * F d m) := by
    unfold osc
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    dsimp only
    rw [he (M+i+1) (by omega),he (M-(i+1)) (by omega),← mul_sub,mul_left_comm]
  rw [heq,osc_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [layerCost,sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_left (coprime_hit n d M h hn (Nat.zero_le P |>.trans_lt (mem_Ioc.mp hd).1)
    (by omega) w) vonMangoldt_nonneg

theorem signed_layer (P Q B N h : ℕ) (hp : P ≤ Q) (hb : 1 ≤ B) (hs : B+Q+h < N) (w : ℕ → ℝ) :
    |∑ n ∈ Icc 1 B, osc (N-n) h w (fun m => clean P n m - mixed P Q n m)| ≤
      (Real.log B * layerCost P Q * variation w h) * ((B:ℝ) * (1+Real.log B)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  have hv : 0 ≤ variation w h := by unfold variation; positivity
  have hc : 0 ≤ layerCost P Q := sum_nonneg fun _ _ => vonMangoldt_nonneg
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (divisor_total B) (by positivity : 0 ≤ Real.log B * layerCost P Q * variation w h))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  apply (row_layer P Q n (N-n) h hp h1 (by omega) w).trans
  have hm : |mass P n| ≤ Real.log B := by
    unfold mass
    rw [abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    apply le_trans _ (Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < n) (by exact_mod_cast h2))
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1,by omega⟩
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ layerCost P Q * ((n.divisors.card:ℝ) * variation w h))).trans
  exact le_of_eq (by ring)

end
end TrianglePrimitive
#print axioms TrianglePrimitive.coprime_hit
#print axioms TrianglePrimitive.signed_layer
#print axioms TrianglePrimitive.row_layer
#print axioms TrianglePrimitive.layer_eq
