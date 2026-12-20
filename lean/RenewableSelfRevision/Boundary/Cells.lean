import RenewableSelfRevision.Renewal.Sharp
import RenewableSelfRevision.Boundary.Kernel

/-! A drive-conditional law on the actual stopped history. An offer
means a funded offer. Any shortage is a complementary direct branch. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Renewal

structure Events (Ω : Type*) [MeasurableSpace Ω] where
  prepared : Set Ω
  offer : Set Ω
  live : Set Ω
  correct : Set Ω
  service : Set Ω
  opposite : Set Ω
  paid : live ⊆ prepared ∩ offer
  mp : MeasurableSet prepared
  mu : MeasurableSet offer
  ml : MeasurableSet live
  ma : MeasurableSet correct
  ms : MeasurableSet service
  mo : MeasurableSet opposite

namespace Events

variable {Ω : Type*} [MeasurableSpace Ω] (E : Events Ω) (μ : Measure Ω)

def direct := (E.prepared \ E.offer) ∩ E.service
def turn := ((E.live ∩ E.correct) ∩ E.service) ∩ E.opposite

def cells : LiveCells :=
  ⟨μ.real E.turn,
   μ.real (((E.live ∩ E.correct) ∩ E.service) \ E.opposite),
   μ.real (((E.live ∩ E.correct) \ E.service) ∩ E.opposite),
   μ.real (((E.live ∩ E.correct) \ E.service) \ E.opposite),
   μ.real (((E.live \ E.correct) ∩ E.service) ∩ E.opposite),
   μ.real (((E.live \ E.correct) ∩ E.service) \ E.opposite),
   μ.real (((E.live \ E.correct) \ E.service) ∩ E.opposite),
   μ.real (((E.live \ E.correct) \ E.service) \ E.opposite),
   measureReal_nonneg,measureReal_nonneg,measureReal_nonneg,measureReal_nonneg,
   measureReal_nonneg,measureReal_nonneg,measureReal_nonneg,measureReal_nonneg⟩

theorem service_cells [IsFiniteMeasure μ] :
    (E.cells μ).mso + (E.cells μ).msi = μ.real ((E.live ∩ E.correct) ∩ E.service) ∧
    (E.cells μ).wso + (E.cells μ).wsi = μ.real ((E.live \ E.correct) ∩ E.service) :=
  ⟨measureReal_inter_add_diff E.mo,measureReal_inter_add_diff E.mo⟩

theorem match_cells [IsFiniteMeasure μ] :
    (E.cells μ).matched = μ.real (E.live ∩ E.correct) ∧
    (E.cells μ).wrong = μ.real (E.live \ E.correct) := by
  constructor
  · rw [LiveCells.matched,(E.service_cells μ).1,add_assoc]
    exact (congrArg (μ.real ((E.live ∩ E.correct) ∩ E.service) + ·)
      (measureReal_inter_add_diff (μ:=μ) (s:=(E.live ∩ E.correct) \ E.service) E.mo)).trans
        (measureReal_inter_add_diff E.ms)
  rw [LiveCells.wrong,(E.service_cells μ).2,add_assoc]
  exact (congrArg (μ.real ((E.live \ E.correct) ∩ E.service) + ·)
    (measureReal_inter_add_diff (μ:=μ) (s:=(E.live \ E.correct) \ E.service) E.mo)).trans
      (measureReal_inter_add_diff E.ms)

theorem live_cells [IsFiniteMeasure μ] : (E.cells μ).live = μ.real E.live := by
  rw [LiveCells.live,(E.match_cells μ).1,(E.match_cells μ).2,measureReal_inter_add_diff E.ma]

theorem served [IsFiniteMeasure μ] : (E.cells μ).service = μ.real (E.live ∩ E.service) := by
  rw [LiveCells.service,add_assoc (_+_) _ _,(E.service_cells μ).1,(E.service_cells μ).2,
    Set.diff_inter_right_comm,Set.inter_right_comm E.live E.correct E.service,
    measureReal_inter_add_diff E.ma]

theorem opposite_cells [IsFiniteMeasure μ] :
    (E.cells μ).opposite = μ.real (E.live ∩ E.opposite) := by
  have he (A : Set Ω) : μ.real ((A ∩ E.service) ∩ E.opposite) +
      μ.real ((A \ E.service) ∩ E.opposite) = μ.real (A ∩ E.opposite) := by
    rw [Set.diff_inter_right_comm,Set.inter_right_comm A E.service E.opposite,
      measureReal_inter_add_diff E.ms]
  change μ.real (((E.live ∩ E.correct) ∩ E.service) ∩ E.opposite) +
    μ.real (((E.live ∩ E.correct) \ E.service) ∩ E.opposite) +
    μ.real (((E.live \ E.correct) ∩ E.service) ∩ E.opposite) +
    μ.real (((E.live \ E.correct) \ E.service) ∩ E.opposite) = _
  rw [he,add_assoc,he,Set.diff_inter_right_comm,Set.inter_right_comm E.live E.correct E.opposite,
    measureReal_inter_add_diff E.ma]

theorem paid_mass [IsFiniteMeasure μ] :
    μ.real E.direct + (E.cells μ).service ≤ μ.real E.service := by
  have hd : Disjoint E.direct (E.live ∩ E.service) :=
    Set.disjoint_left.mpr fun _ h h' => h.1.2 (E.paid h'.1).2
  rw [served,←measureReal_union hd (E.ml.inter E.ms)]
  exact measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)

end Events
end RenewableSelfRevision.Boundary
