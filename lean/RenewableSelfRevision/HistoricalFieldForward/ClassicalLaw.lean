import RenewableSelfRevision.HistoricalFieldForward.Exchange

/-! Classical PDE on a positive compact time window from spatial
regularity of the density. There is no time derivative hypothesis. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

open HistoricalFieldPaths
open HistoricalFieldClosure.Stopping
variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

variable (x : State I X ι) {t : ℝ} (ht : 0 < t)
    {Q : I → PDE.Data ι} (hQ : ∀ i, ∀ᵐ y, Q i y = (q C G b m c x i t y).toReal)

variable [DecidableEq ι]

include ht hQ in
theorem pair_rhs (hI : ∀ i, Integrable (Q i)) (j : I) (ξ : ι → ℝ)
    {D U DD : ι → PDE.Data ι}
    (J : PDE.Jet m (c j) (Q j) (exchange C G b x (t:=t) Q j) D U DD) :
    PDE.FT (PDE.op m D DD (exchange C G b x (t:=t) Q j)) ξ =
      mean C G b m c (forward C G m c (pick j) ξ) t x := by
  rw [J.operator,exchange_eq C G b m c x ht hQ hI,
    ← kernel_select C G b m c x ht hQ j ξ,mean]
  exact (integral_add (source_int C G b m c x j ξ)
    (kernel_drift C G b m c x ht j ξ)).symm

theorem classical_law (j : I) {a d : ℝ} (ha : 0 < a)
    {u : ℝ} (hu : u ∈ Ioo a d) (y : ι → ℝ)
    {ρ : ℝ → I → PDE.Data ι} {R : ℝ → PDE.Data ι}
    (hρ : ∀ s ∈ Icc a d, ∀ i, ∀ᵐ z, ρ s i z = (q C G b m c x i s z).toReal)
    (hi : ∀ s ∈ Icc a d, ∀ i, Integrable (ρ s i))
    (hr : PDE.Regular (fun s => ρ s j) R)
    (hj : ∀ s ∈ Icc a d, ∃ D U DD, PDE.Jet m (c j) (ρ s j)
      (exchange C G b x (t:=s) (ρ s) j) D U DD ∧
        R s = PDE.op m D DD (exchange C G b x (t:=s) (ρ s) j)) :
    HasDerivAt (fun s => ρ s j y) (R u y) u := by
  refine PDE.pointwise hr (fun s ξ => mean C G b m c (mode (pick j) ξ) s x)
    (fun ξ => time_test C G b m c x (mode_test (pick j) ξ (pick_le j)) (mode_cont _ _))
    (fun s hs ξ => transform_selected C G b m c x (ha.trans_le hs.1) (hρ s hs) j ξ)
    ?_ hu y
  intro s hs ξ
  obtain ⟨D,U,DD,hJ,hR⟩ := hj s hs
  rw [hR,pair_rhs C G b m c x (ha.trans_le hs.1) (hρ s hs) (hi s hs) j ξ hJ]
  exact equation C G b m c _ ξ (pick_le j) x (ha.le.trans hs.1)


end Reaction

end RenewableSelfRevision.HistoricalFieldForward
