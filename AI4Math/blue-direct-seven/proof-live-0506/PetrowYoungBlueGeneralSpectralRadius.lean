import PetrowYoungBlueFiniteFieldSpectral
open Finset
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 950000
/-- Finite spectrum, roots may repeat. Uniform growth of power sums forces
each individual spectral radius, with no dependence on the weak constant. -/
theorem radii {ι:Type*} [Fintype ι] [Nonempty ι] (a:ι→ℂ) (R C:ℝ) (hR:0<R)
    (h:∀n:ℕ,‖∑ i:ι,(a i)^n‖≤C*R^n) (i₀:ι):‖a i₀‖≤R:=by
  classical
  let S:= (univ.image a).erase (a i₀)
  let f (T:Finset ℂ) (i:ι):=∏ b∈T,(a i-b)
  have bound (T:Finset ℂ):∃K:ℝ,∀n:ℕ,‖∑i:ι,f T i*(a i)^n‖≤K*R^n:=by
    induction T using Finset.induction_on with
    | empty=>exact ⟨C,by simpa [f] using h⟩
    | @insert b T fresh IH=>
      obtain ⟨K,HK⟩:=IH
      refine ⟨K*(R+‖b‖),?_⟩;intro n
      have eq:(∑i:ι,f (insert b T) i*(a i)^n)=(∑i:ι,f T i*(a i)^(n+1))-b*(∑i:ι,f T i*(a i)^n):=by
        rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _
        simp only [f,prod_insert fresh,pow_succ];ring
      rw [eq]
      apply (norm_sub_le _ _).trans
      rw [norm_mul];apply (add_le_add (HK _) (mul_le_mul_of_nonneg_left (HK n) (norm_nonneg _))).trans
      rw [pow_succ];apply le_of_eq;ring
  let T:=univ.filter (fun i:ι=>a i=a i₀)
  have pt:0<T.card:=card_pos.mpr ⟨i₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ft:f S i₀≠0:=by apply prod_ne_zero_iff.mpr;intro b hb;exact sub_ne_zero.mpr (mem_erase.mp hb).1.symm
  let g:ℂ:=(T.card:ℂ)*f S i₀
  have gp:0<‖g‖:=norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast pt.ne') ft)
  have evaln (n:ℕ):(∑ i:ι,f S i*(a i)^n)=g*(a i₀)^n:=by
    rw [←sum_subset (subset_univ T) (fun i _ hi=>show f S i*(a i)^n=0 from by
      have hn:a i≠a i₀:=fun e=>hi (mem_filter.mpr ⟨mem_univ _,e⟩)
      have hs:a i∈S:=mem_erase.mpr ⟨hn,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
      have hf:f S i=0:=prod_eq_zero hs (sub_self _)
      rw [hf,zero_mul])]
    calc
      _ = ∑_i∈T,f S i₀*(a i₀)^n:=by apply sum_congr rfl;intro i hi;dsimp only [f];rw [(mem_filter.mp hi).2]
      _ = _:=by simp [g,nsmul_eq_mul,mul_assoc]
  obtain ⟨K,HK⟩:=bound S
  apply PetrowYoungField.spectral_radius (C:=K/‖g‖) hR
  intro n
  have H:=HK n;rw [evaln,norm_mul,norm_pow] at H
  apply (mul_le_mul_iff_right₀ gp).mp
  calc
    _ ≤ K*R^n:=H
    _ = _:=by field_simp
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.radii