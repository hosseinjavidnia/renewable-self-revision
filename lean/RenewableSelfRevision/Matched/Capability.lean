import RenewableSelfRevision.Renewal.Cuts

/-! No optimization oracle is needed for a positive support test. -/
noncomputable section
namespace RenewableSelfRevision.Matched
open Renewal

theorem half {A : Set ℝ} (h : 0 < capability A) :
    ∃ a ∈ A, capability A/2 < a := by
  obtain ⟨a,ha,hu⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty 0 A)
    (show capability A/2 < sSup (insert 0 A) from half_lt_self h)
  rcases ha with h0|h1
  · have he : a = 0 := h0
    exact False.elim ((not_lt_of_ge (half_pos h).le) (he ▸ hu))
  · exact ⟨a,h1,hu⟩

theorem finite_menu {T : Type*} [Fintype T] [Nonempty T] (f : T → ℝ)
    (h : ∀ t, 0 ≤ f t) :
    ∃ t, capability (Set.range f) = f t ∧ ∀ u, f u ≤ f t := by
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image f ⟨Classical.arbitrary T,Finset.mem_univ _⟩
  have hh (u) := ht u (Finset.mem_univ _)
  have he : IsGreatest (insert (0:ℝ) (Set.range f)) (f t) := by
    refine ⟨Set.subset_insert _ _ ⟨t,rfl⟩,?_⟩
    rintro a (h0|⟨u,rfl⟩)
    · exact (show a = 0 from h0).le.trans (h t)
    exact hh u
  exact ⟨t,he.csSup_eq,hh⟩

end RenewableSelfRevision.Matched
