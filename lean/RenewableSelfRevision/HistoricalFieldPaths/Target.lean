import RenewableSelfRevision.HistoricalFieldPaths.Autonomy
import RenewableSelfRevision.HistoricalFieldPaths.Success

/-! S12.145 uses the mature phases intersected with the closed field
order interval. Clopen phase entrance agrees along every admissible path. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Target
open HistoricalFieldAudit
variable {I K ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [Fintype ι]
    (C : Channels I) (G : Gate (Profile K × (ι → ℝ))) (P : Heat K)
    (m : ι → Mode) (c : I → ι → ℝ)

def target (J : Set I) (U : ℝ) :=
  {y : State I (Profile K) ι | y.1 ∈ J ∧ ∀ ξ, y.2.1 ξ ∈ Icc 0 U}

theorem reduction {β a : ℝ} (hb : 0 < β) (ha : 0 < a) {g : Profile K}
    (hg : ∀ ξ, a ≤ g ξ) (x : State I (Profile K) ι) (hf : ∀ ξ, 0 ≤ x.2.1 ξ)
    (J : Set I) (D : Set (State I (Profile K) ι)) :
    let M := {y : State I (Profile K) ι | y.1 ∈ J}
    let B : Set (State I (Profile K) ι) := target J (max ‖x.2.1‖ (‖g‖/β))
    ∀ᵐ z ∂Construction.law C G (P.background β g) m c x,
      Hit.times B z = Hit.times M z ∧ Hit.τ B z = Hit.τ M z ∧
        (z ∈ Hit.success B D ↔ z ∈ Hit.success M D) := by
  intro M B
  filter_upwards [Construction.autonomous C G (P.background β g) m c x] with z hz
  have he : Hit.times B z = Hit.times M z := by
    ext t
    refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun ξ => ?_⟩⟩
    rw [hz t h.1]
    have hu := P.profile_bounds hb ha hg hf le_rfl h.1 ξ
    simpa [Heat.background,max_eq_left (show 0 ≤ t from h.1)] using hu
  simp only [Hit.success,Hit.occurs,Hit.τ,mem_inter_iff,mem_setOf_eq,he,and_self,iff_self]

end Target

end RenewableSelfRevision.HistoricalFieldPaths
