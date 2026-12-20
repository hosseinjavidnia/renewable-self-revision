import RenewableSelfRevision.ReadoutAudit.Granted
import RenewableSelfRevision.Recovery.Sleeve

open Set Real MeasureTheory ProbabilityTheory
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

/- O is the actual paid opening, S is service, H is retention of one
usable pellet, and Q is the potential late receipt. These events are all
measured on a single pre-opening row. The sensor cannot see Q early. -/
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {b u v q : ℝ} {S H O Q : Set Y}

theorem outlet (x : Bool) (ho : μ.real O ≤ u)
    (hs : μ.real (S \ O) ≤ (1-μ.real O)*b) (ht : μ.real (S ∩ O) ≤ μ.real O*v)
    (empty : x = false → μ.real O = 0)
    (old : x = false → (S ∩ H) \ O ⊆ Q)
    (new : (S ∩ H) ∩ O ⊆ Q)
    (hq : μ.real Q = q)
    (ih : IndepSet (S ∩ O) Q μ) (il : IndepSet (S \ O) Q μ) :
    Grant b u v q x (μ.real S) (μ.real (S ∩ H)) := by
  have prod {E : Set Y} (h : IndepSet E Q μ) : μ.real (E ∩ Q) = μ.real E*q := by
    rw [←hq]
    simp only [Measure.real,h.measure_inter_eq_mul,ENNReal.toReal_mul]
  have decomp (A : Set Y) : μ.real A ≤ μ.real (A \ O) + μ.real (A ∩ O) := by
    have hu : A ⊆ (A \ O) ∪ (A ∩ O) := by
      intro i hi
      exact (em (i ∈ O)).elim (fun h => Or.inr ⟨hi,h⟩) (fun h => Or.inl ⟨hi,h⟩)
    exact (measureReal_mono hu).trans (measureReal_union_le _ _)
  have tail : μ.real ((S ∩ H) ∩ O) ≤ μ.real (S ∩ O)*q := by
    rw [←prod ih]
    exact measureReal_mono (fun _ h => ⟨⟨h.1.1,h.2⟩,new h⟩)
  have hh : μ.real ((S ∩ H) \ O) ≤ if x then μ.real (S \ O) else μ.real (S \ O)*q := by
    cases x
    · simp only [Bool.false_eq_true,if_false]
      rw [←prod il]
      exact measureReal_mono (fun _ h => ⟨⟨h.1.1,h.2⟩,old rfl h⟩)
    exact measureReal_mono (fun _ h => ⟨h.1.1,h.2⟩)
  exact opening x (hq ▸ measureReal_nonneg (μ:=μ) (s:=Q)) ho hs ht empty
    (decomp S) ((decomp _).trans (add_le_add hh tail))

end RenewableSelfRevision.ReadoutAudit
