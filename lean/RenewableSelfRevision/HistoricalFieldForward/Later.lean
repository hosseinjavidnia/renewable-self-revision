import RenewableSelfRevision.HistoricalFieldForward.Rates
import RenewableSelfRevision.HistoricalFieldForward.Material
import RenewableSelfRevision.HistoricalFieldPaths.All
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Renew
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
local notation "μ" => Construction.law C G b m c

open Recorder

def count (p : ℝ≥0 → E) (t : ℝ) :=
  Counter.count (Counter.seen (fun u => (p u.toNNReal).1) t)

def event (a : ℝ) := {p : ℝ≥0 → E |
  Tendsto (fun n : ℕ => count p n / (n:ℝ)) atTop (𝓝 (a*3))}

omit [SecondCountableTopology X] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace X] [BorelSpace X] [Fintype ι] in
theorem measurable (a : ℝ) : MeasurableSet (event (I:=I) (X:=X) (ι:=ι) a) := by
  refine measurableSet_tendsto _ (f:=fun (n : ℕ) (p : ℝ≥0 → E) => count p n / (n:ℝ))
    (fun n => Measurable.div_const (Counter.meas.comp ?_) _)
  exact measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_pi_apply _)

theorem inverse {N : ℝ → ℝ} {a : ℝ} {j k : Fin 6}
    (h : Tendsto (fun t => Pay.labels j k (N t) / t) atTop (𝓝 a)) :
    Tendsto (fun t => N t / t) atTop (𝓝 (a*3)) := by
  have hh : Tendsto (fun t => (Pay.labels j k (N t) - N t/3)/t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (Pay.share _ _ _) hx.le
  have hl := (h.sub hh).mul_const 3
  rw [sub_zero] at hl
  exact hl.congr fun t => by ring

omit [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [Fintype ι] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] in
theorem at_zero (z : Future.Ω E) (t : ℝ) : count (Future.path 0 z) t = visits z t := by
  unfold count visits
  apply congrArg Counter.count
  funext u
  simp [Counter.seen,Future.path,Sample.past,Sample.cutoff,max_comm,Sample.truncate]

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
omit [TopologicalSpace X] in
theorem paid {a : ℝ} (ha : 0 < a) {p : ℝ≥0 → E} (hp : p ∈ event a)
    (hc : ∀ t ≥ 0, ContinuousWithinAt (fun u : ℝ => (p u.toNNReal).1) (Ici t) t)
    (j k : Fin 6) : Tendsto (fun t => Pay.labels j k (count p t) / t) atTop (𝓝 a) := by
  have h : Tendsto (fun t => count p t / t) atTop (𝓝 (a*3)) :=
    Counter.continuous_clock _ hc (by positivity) hp
  simpa using Pay.limit h j k

end Renew

end RenewableSelfRevision.HistoricalFieldForward
