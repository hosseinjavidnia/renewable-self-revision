import RenewableSelfRevision.Schedule
import RenewableSelfRevision.Verified.Heat.Restriction
import RenewableSelfRevision.Verified.Heat.SegmentFlow
import RenewableSelfRevision.HistoricalFieldPaths.Visible
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Composition with the profile observation and precursor equation.
An equilibrium start of the very same flow provides the fixed
background in the coupled model. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real Schedule Schedule.Machine
open scoped ENNReal NNReal
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K] [T2Space K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ} [NeZero N]
    (H : Heat K) (β : ℝ) (g : Profile K)
    (R : Rates N) (m : ι → Mode) (c : Phase N → ι → ℝ)
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (φ : ι → Profile K) (f : Profile K)

local notation "X" => Profile K
local notation "b₀" => H.background β g
local notation "x₀" => initial (N:=N) (ι:=ι) f
local notation "G₀" => modal μ hk (id : X → X) continuous_id φ
local notation "Q₀" => densityAt (device R) b₀ m c μ hk (id : X → X) continuous_id φ (board R) x₀

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [T2Space K] in
theorem coupled_background (hb : 0 < β) (t : ℝ) :
    (b₀).step t (H.integrated β g) = H.integrated β g :=
  H.forced_steady hb g _ (le_max_right t 0)

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [T2Space K]
  [DecidableEq ι] [Nonempty ι] [NeZero N] in
theorem visible (D : ℝ) (lam : ι → ℝ)
    (he : ∀ j, H.Generator (φ j) ((-(D*lam j)) • φ j))
    (ha : ∀ j, (m j).a = β + D*lam j)
    (w : ι → Path) {s t : ℝ} (ht : s ≤ t)
    (x : State (Phase N) X ι) :
    HistoricalFieldPaths.Visible.see φ (Field.move b₀ m c w s t x) =
    (x.1,H.flow β g (t-s) (HistoricalFieldPaths.Visible.see φ x).2 +
       ∑ j, Noise.move (m j) (c x.1 j) (w j) s t 0 • φ j) := by
  apply HistoricalFieldPaths.Visible.update H β g m φ _ c w ht x
  intro j
  simpa only [ha j,add_sub_cancel_left] using he j

theorem precursor_law (i : Fin N) {t : ℝ} (ht : 0 < t) :
    (∀ᵐ y, (Q₀) t (P i) y = (Reaction.q (device R) G₀ b₀ m c x₀ (P i) t y).toReal) ∧
    ∃ D U DD, PDE.Jet m (c (P i)) ((Q₀) t (P i))
      (reaction R G₀ b₀ x₀ t ((Q₀) t) i) D U DD ∧
        ∀ y, HasDerivAt (fun s => (Q₀) s (P i) y)
          (PDE.op m D DD (reaction R G₀ b₀ x₀ t ((Q₀) t) i) y) t :=
  ⟨Machine.law R b₀ m c μ hk id continuous_id φ f i ht,
    Machine.equation R b₀ m c μ hk id continuous_id φ f i ht⟩

end RenewableSelfRevision.Neumann

