import RenewableSelfRevision.Boundary.Kernel

/-! A hidden endpoint cannot be used to switch programs. Positive mass
on a change with service and a reliability floor must both hold for
the same physical table. The admissible uncertainty set may be infinite. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Experiment
open Finset MeasureTheory
open scoped Classical
variable {A O S M : Type*} [Fintype O] [MeasurableSpace S]
    (E : Experiment A O S) (D : Menu (Table A O M))
    (n : ℕ) (H : History A O) (F T : Set S) (α : ℝ)

def eligible (c : Table A O M) (μ : Measure S) :=
  α ≤ (E.stopped (c.compile n) H μ).real F ∧
  0 < (E.stopped (c.compile n) H μ).real (F ∩ T)

def simultaneous (U : Set (Measure S)) :=
  ∃ c ∈ D.allowed, ∀ μ ∈ U, E.eligible n H F T α c μ

theorem joint_test (U : Set (Measure S)) (h : ∀ μ ∈ U, IsFiniteMeasure μ)
    (hf : MeasurableSet F) (ht : MeasurableSet T) :
    E.simultaneous D n H F T α U ↔
      (D.allowed.filter fun c => ∀ μ ∈ U,
        α ≤ (E.objective (F.indicator (fun _ => 1))).evaluate (c.compile n) H μ ∧
        0 < (E.objective ((F ∩ T).indicator (fun _ => 1))).evaluate (c.compile n) H μ).Nonempty := by
  simp only [simultaneous,eligible,Finset.Nonempty,mem_filter]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  apply forall_congr'
  intro μ
  apply forall_congr'
  intro hm
  haveI := h μ hm
  rw [E.reliability F hf,E.reliability (F ∩ T) (hf.inter ht)]

theorem conflict (U : Set (Measure S)) :
    ¬E.simultaneous D n H F T α U ↔
    ∃ B : Finset (Measure S), (↑B : Set (Measure S)) ⊆ U ∧ B.card ≤ D.allowed.card ∧
      ∀ c ∈ D.allowed, ∃ μ ∈ B, ¬E.eligible n H F T α c μ := by
  constructor
  · intro h
    have hh (c : ↥D.allowed) : ∃ μ ∈ U, ¬E.eligible n H F T α c.val μ := by
      by_contra! h'
      exact h ⟨c.val,c.property,h'⟩
    choose f hf hg using hh
    refine ⟨D.allowed.attach.image f,?_,card_image_le.trans card_attach.le,?_⟩
    · intro μ hμ
      obtain ⟨c,_,rfl⟩ := mem_image.mp hμ
      exact hf c
    intro c hc
    exact ⟨f ⟨c,hc⟩,mem_image_of_mem _ (mem_attach _ _),hg ⟨c,hc⟩⟩
  rintro ⟨B,hB,_,h⟩ ⟨c,hc,he⟩
  obtain ⟨μ,hμ,hf⟩ := h c hc
  exact hf (he μ (hB hμ))

end RenewableSelfRevision.Boundary.Experiment
