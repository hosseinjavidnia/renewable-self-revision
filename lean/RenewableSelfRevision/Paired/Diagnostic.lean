import RenewableSelfRevision.Paired.Observations
import RenewableSelfRevision.Paired.Projection
import RenewableSelfRevision.Placement.Triangle
import RenewableSelfRevision.Spill.Records

/-! The leading cost of the half-rate constraint for the actual offer laws
and the triangular readiness test. The limits concern long histories at
each sufficiently large capacity. No claim is made here about the sign
of a finite-capacity correction. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Markov Upper Filter Topology
open scoped Classical

theorem geometry : Joint.Geometry triangle (1/2) := Placement.Tri.geometry

def predictedShortfall (r : Rule) : ℝ := project (weights r) (limitSpills r geometry)

def leadingCost (r : Rule) : ℝ :=
  let d := design r
  Joint.cost d.law () d.signal revision store triangle -
    Joint.cost d.law () d.signal (0 : Signal →L[ℝ] ℝ) store triangle

theorem target_eq (r : Rule) :
    Spill.target (design r).law () (design r).signal store revision geometry =
      predictedShortfall r :=
  projection_formula geometry r

/-- The extra leading cost is positive exactly when the population projection
of the limiting scaled spills is nonzero. -/
theorem diagnostic (r : Rule) :
    0 ≤ leadingCost r ∧ (leadingCost r = 0 ↔ predictedShortfall r = 0) ∧
    (0 < leadingCost r ↔ predictedShortfall r ≠ 0) := by
  let d := design r
  obtain ⟨hn,he⟩ := Spill.difference d.law () d.signal store geometry revision
  have hz : leadingCost r = 0 ↔ predictedShortfall r = 0 := by
    rw [← target_eq, leadingCost, sub_eq_zero]
    exact he
  exact ⟨hn,hz, (lt_iff_le_and_ne.trans
    (and_iff_right hn)).trans (ne_comm.trans (not_congr hz))⟩

theorem ruleD_test :
    leadingCost .D = 0 ↔ 2 * (limitSpills .D geometry).1 = (limitSpills .D geometry).2 := by
  rw [(diagnostic .D).2.1, predictedShortfall]
  simp only [weights, project]
  constructor <;> intro h <;> linarith

theorem ruleE_zero :
    predictedShortfall .E = 0 ∧ leadingCost .E = 0 := by
  have h : predictedShortfall .E = 0 := by simp [predictedShortfall, project, weights]
  exact ⟨h, (diagnostic .E).2.1.mpr h⟩

/-- The two log-probability exponents use the same path law. The second
also requires the centered count to lie in the prescribed rate window. -/
theorem cost_limit (r : Rule) :
    let d := design r
    let unmarked := fun B (_ : ℝ) => d.ready B
    let marked := Joint.counted d.law d.signal revision d.ready (fun x => ‖x‖)
    let upper := fun f B => (gammaSup d.law.weightPath f () B).toReal
    let lower := fun f B => (gammaInf d.law.weightPath f () B).toReal
    Tendsto (fun B => B^2 * (upper unmarked B - upper marked B)) atTop (𝓝 (leadingCost r)) ∧
    Tendsto (fun B => B^2 * (lower unmarked B - lower marked B)) atTop (𝓝 (leadingCost r)) := by
  let d := design r
  have hg : Joint.Gauge (fun x : ℝ => ‖x‖) 1 :=
    ⟨one_pos, fun _ => le_rfl, fun _ => by rw [one_mul]⟩
  have h := Spill.increment d.law () d.signal d.ready d.other d.posting store
    (centered r) d.no_other d.debit_net geometry d.readiness revision hg (fun _ => ())
  have he := Spill.extra_cost d.law () d.signal store revision triangle
  change leadingCost r = _ at he
  rw [he]
  exact h.2

end RenewableSelfRevision.Paired
