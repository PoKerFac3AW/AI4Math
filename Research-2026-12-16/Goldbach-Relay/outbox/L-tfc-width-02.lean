import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

theorem Conjectures.Tfc.Width02 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ), IsCompact K → K.Nonempty → ContinuousOn A K → ContinuousOn h K → ∀ m : ℝ, IsLeast (Set.image A K) m → ∃ l u : ℝ, IsLeast (Set.image h (K ∩ {x | A x = m})) l ∧ IsGreatest (Set.image h (K ∩ {x | A x = m})) u) := by
  intro X _ _ K A h hK hKne hA hcont m hm
  let S : Set X := K ∩ {x | A x = m}
  have hSne : S.Nonempty := by
    obtain ⟨x, hxK, hAx⟩ := hm.1
    exact ⟨x, hxK, hAx⟩
  have hSclosed : IsClosed S := by
    have hclosed : IsClosed ({m} : Set ℝ) := isClosed_singleton
    simpa [S, Set.preimage] using hA.preimage_isClosed_of_isClosed hK.isClosed hclosed
  have hScomp : IsCompact S := hK.of_isClosed_subset hSclosed Set.inter_subset_left
  have hhS : ContinuousOn h S := hcont.mono Set.inter_subset_left
  obtain ⟨x_min, hx_min, hmin⟩ := hScomp.exists_isMinOn hSne hhS
  obtain ⟨x_max, hx_max, hmax⟩ := hScomp.exists_isMaxOn hSne hhS
  refine ⟨h x_min, h x_max, ?_, ?_⟩
  · refine ⟨⟨x_min, hx_min, rfl⟩, ?_⟩
    rintro y ⟨x, hxS, rfl⟩
    exact hmin hxS
  · refine ⟨⟨x_max, hx_max, rfl⟩, ?_⟩
    rintro y ⟨x, hxS, rfl⟩
    exact hmax hxS
