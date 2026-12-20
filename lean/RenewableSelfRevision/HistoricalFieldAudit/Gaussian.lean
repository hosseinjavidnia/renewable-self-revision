import RenewableSelfRevision.HistoricalFieldAudit.Moment
import RenewableSelfRevision.HistoricalFieldAudit.Weight

/-! Equilibrium of the unswitched mode law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace Mode
variable (m : Mode)

def equilibriumVar : ℝ≥0 := ⟨m.σ^2/(2*m.a),by have := m.ha; positivity⟩
def equilibrium := gaussianReal 0 m.equilibriumVar

instance : IsProbabilityMeasure m.equilibrium := by unfold equilibrium; infer_instance

theorem var_split (h : ℝ≥0) : m.c2 h * m.equilibriumVar + m.var h = m.equilibriumVar := by
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_mul,m.var_eq]
  simp only [c2,equilibriumVar,NNReal.coe_mk,m.c_sq]
  ring

theorem preserve (h : ℝ≥0) :
    MeasurePreserving (fun p : ℝ × Ω => m.c h*p.1 + m.Z h p.2)
      (m.equilibrium.prod gaussianLimit) m.equilibrium := by
  let f (x : ℝ) := m.c h * x
  have hf : Measurable f := measurable_const.mul measurable_id
  have hg := (m.Zlaw h).measurable
  have hX : (m.equilibrium.prod gaussianLimit).map (f ∘ Prod.fst) =
      gaussianReal 0 (m.c2 h * m.equilibriumVar) := by
    rw [← Measure.map_map hf measurable_fst,measurePreserving_fst.map_eq]
    unfold f equilibrium
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  have hY : (m.equilibrium.prod gaussianLimit).map (m.Z h ∘ Prod.snd) =
      gaussianReal 0 (m.var h) := by
    rw [← Measure.map_map hg measurable_snd,measurePreserving_snd.map_eq,(m.Zlaw h).map_eq]
  have hi : IndepFun (f ∘ Prod.fst) (m.Z h ∘ Prod.snd) (m.equilibrium.prod gaussianLimit) :=
    indepFun_prod hf hg
  have he := gaussianReal_add_gaussianReal_of_indepFun hi hX hY
  rw [zero_add,m.var_split] at he
  exact ⟨(hf.comp measurable_fst).add (hg.comp measurable_snd),he⟩
end Mode

variable {ι : Type*} [Fintype ι] (m : ι → Mode)
def equilibrium := Measure.pi fun i => (m i).equilibrium

instance : IsProbabilityMeasure (equilibrium m) := by unfold equilibrium; infer_instance

theorem equilibrium_preserved (h : ℝ≥0) :
    MeasurePreserving (fun p : (ι → ℝ) × Wiener.Sample ι =>
      fun i => (m i).c h * p.1 i + (m i).Z h (p.2 i))
      ((equilibrium m).prod (Wiener.base ι)) (equilibrium m) := by
  have he := measurePreserving_arrowProdEquivProdArrow ℝ Ω ι
    (fun i => (m i).equilibrium) (fun _ => gaussianLimit)
  have hu := measurePreserving_pi (fun i => (m i).equilibrium.prod gaussianLimit)
    (fun i => (m i).equilibrium)
    (f:=fun i p => (m i).c h * p.1 + (m i).Z h p.2) (fun i => (m i).preserve h)
  exact hu.comp he.symm

theorem equilibrium_test (h : ℝ≥0) {f : (ι → ℝ) → ℝ} (hf : Test f) :
    (∫ y, ∫ ω : Wiener.Sample ι, f (fun i => (m i).c h * y i + (m i).Z h (ω i))
        ∂Wiener.base ι ∂equilibrium m) = ∫ y, f y ∂equilibrium m := by
  have hp := equilibrium_preserved m h
  have hi := hp.integrable_comp_of_integrable (hf.int (equilibrium m))
  have he := integral_map (μ:=(equilibrium m).prod (Wiener.base ι)) hp.measurable.aemeasurable (f:=f) hf.1.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact (integral_prod _ hi).symm.trans he.symm

end RenewableSelfRevision.HistoricalFieldAudit
