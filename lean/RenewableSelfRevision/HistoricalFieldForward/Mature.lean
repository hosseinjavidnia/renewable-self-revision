import RenewableSelfRevision.HistoricalFieldForward.Paid
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Recorder
open HistoricalFieldPaths HistoricalFieldAudit Cycle
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X]
    (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : Fin 6 → ι → ℝ) {r : ℝ} (hr : 0 < r)

theorem mature (x : State (Fin 6) X ι)
    {a : ℝ} (ha : 0 < a) (h : ∀ᵐ z ∂Construction.law (channels hr) G b m c x,
      Tendsto (fun t => (∫ u in Ioc 0 t, G.read (Sample.X z u).2) / t) atTop (𝓝 a)) :
    ∀ᵐ z ∂Construction.law (channels hr) G b m c x,
      Tendsto (fun t => visits z t / t) atTop (𝓝 (r*a)) ∧ ∀ j k : Fin 6,
      Tendsto (fun t => Pay.labels j k (visits z t) / t) atTop (𝓝 (r*a/3)) := by
  let C := channels hr
  have he (z : Construction.Ω (Fin 6) X ι) (u : ℝ) :
      (C.marks G).rate (Sample.X z u) = r * G.read (Sample.X z u).2 := add_zero _
  have hn : ∀ᵐ z ∂Construction.law C G b m c x,
      Tendsto (fun t => intensity C G z t / t) atTop (𝓝 (r*a)) := by
    filter_upwards [h] with z hz
    refine (hz.const_mul r).congr fun t => ?_
    unfold intensity
    simp_rw [he,integral_const_mul,mul_div_assoc]
  have hi := cumulative C G b m c (by exact (show ∀ i : Fin 6, i+1 ≠ i by decide))
    (fun _ => rfl) x hn
  filter_upwards [hi] with z hz
  have hl : Tendsto (fun t => visits z t / t) atTop (𝓝 (r*a)) :=
    Counter.continuous_clock (fun u => (Sample.X z u).1)
      (fun t ht => (Sample.right z t ht).fst) (mul_pos hr ha) hz
  exact ⟨hl,Pay.limit hl⟩

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
