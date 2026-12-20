import RenewableSelfRevision.HistoricalFieldForward.Rate
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Recorder
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
open HistoricalFieldPaths
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (HistoricalFieldPaths.Memory (State I X ι))
local notation "M" => C.marks G
local notation "S" => Construction.sys C G b m c
local notation "L" => Switch.run (HistoricalFieldPaths.System.recorded (Construction.sys C G b m c))
variable (hne : ∀ i, C.go i ≠ i)
    (hd : ∀ i, C.ω i = 0)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
local notation "μ" => Construction.law C G b m c

include hd hne in
omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem cumulative (x : E) {a : ℝ} (ha : ∀ᵐ z ∂μ x,
    Tendsto (fun t => intensity C G z t / t) atTop (𝓝 a)) :
    ∀ᵐ z ∂μ x, Tendsto (fun n : ℕ => visits z n / (n:ℝ)) atTop (𝓝 a) := by
  refine Estimate.rate (N:=fun z n => visits z n)
    (A:=fun z n => intensity C G z n) ?_ ?_ ?_
  · intro θ n
    suffices h : Estimate.mgf (fun z n => visits z n) (fun z n => intensity C G z n) θ n =
        fun z => price C G n θ (Sample.past n z) by
      rw [h]; exact (price_meas C G n θ).comp (Sample.past_meas n)
    funext z
    unfold price Estimate.mgf intensity visits Sample.past
    dsimp only
    rw [Exposure.agree _ (C.rate_cont G) (Sample.X z) (Sample.right z)]
  · exact fun θ n => identity C G b m c hne hd x (Nat.cast_nonneg n) θ
  filter_upwards [ha] with z hz
  exact hz.comp tendsto_natCast_atTop_atTop

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
