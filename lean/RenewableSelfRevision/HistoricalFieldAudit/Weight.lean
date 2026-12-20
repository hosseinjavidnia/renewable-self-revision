import RenewableSelfRevision.HistoricalFieldAudit.Mode

/-! A fixed schedule may move the deterministic part of the mean.
Reaction weights must stay inside the bridge integral. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace Mode
variable (m : Mode)

def endpoint (T : ℝ≥0) (b : Path) (ω : Ω) : ℝ := b T + m.Z T ω

theorem end_law (T : ℝ≥0) (b : Path) :
    MeasurePreserving (m.endpoint T b) gaussianLimit (gaussianReal (b T) (m.var T)) := by
  refine ⟨measurable_const.add (m.Zlaw T).measurable,?_⟩
  change Measure.map ((fun z => b T + z) ∘ m.Z T) _ = _
  rw [← Measure.map_map (by fun_prop) (m.Zlaw T).measurable,(m.Zlaw T).map_eq,
    gaussianReal_map_const_add,zero_add]

def noiseLaw (T : ℝ≥0) := gaussianLimit.map (residual (m.U T))

instance (T : ℝ≥0) : IsProbabilityMeasure (m.noiseLaw T) :=
  Measure.isProbabilityMeasure_map (residual_measurable _).aemeasurable

theorem pair_law (T : ℝ≥0) (b : Path) :
    MeasurePreserving (fun ω => (m.endpoint T b ω,residual (m.U T) ω))
      gaussianLimit ((gaussianReal (b T) (m.var T)).prod (m.noiseLaw T)) := by
  have he := (m.end_law T b).measurable
  have hr := residual_measurable (m.U T)
  have hi : IndepFun (m.endpoint T b) (residual (m.U T)) gaussianLimit :=
    (residual_independent (m.U T)).symm.comp
      (φ:=fun x : ℝ => b T + m.c T * x) (by fun_prop) measurable_id
  exact ⟨he.prodMk hr,by rw [(indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable
    hr.aemeasurable).mp hi,(m.end_law T b).map_eq]; rfl⟩

@[fun_prop] theorem var_cont : Continuous m.var := by
  unfold var c2
  fun_prop

@[fun_prop] theorem coeff_cont (T : ℝ≥0) : Continuous (m.coeff T) := by
  unfold coeff
  fun_prop

def shifted (T : ℝ≥0) (b : Path) (ω : Ω) : Path :=
  ⟨fun s => b (min s T) + m.Z (min s T) ω, by
    unfold Z
    exact (b.continuous.comp (continuous_id.min continuous_const)).add
      ((m.ccontinuous.comp (continuous_id.min continuous_const)).mul
       ((continuous_brownian ω).comp (m.Ucontinuous.comp (continuous_id.min continuous_const))))⟩

def bridge (T : ℝ≥0) (b : Path) (y : ℝ) (w : Path) : Path :=
  ⟨fun s => b (min s T) + (m.c (min s T) * w (m.U (min s T)) +
    m.coeff T (min s T) * (y - b T)),by fun_prop⟩

theorem rebuild (T : ℝ≥0) (b : Path) (ω : Ω) :
    m.bridge T b (m.endpoint T b ω) (residual (m.U T) ω) = m.shifted T b ω := by
  ext s
  change b (min s T) + (m.c (min s T) * _ + _ * (b T + m.Z T ω - b T)) = _
  rw [add_sub_cancel_left,m.reconstruct T (min_le_right s T)]
  rfl

theorem measurable_bridge (T : ℝ≥0) (b : Path) :
    Measurable (fun p : ℝ × Path => m.bridge T b p.1 p.2) := by
  refine (ContinuousMap.measurable_iff_eval _).mpr fun s => ?_
  exact measurable_const.add ((measurable_const.mul
    ((Wiener.eval_measurable _).comp measurable_snd)).add
    (measurable_const.mul (measurable_fst.sub measurable_const)))

end Mode

variable {ι : Type*} [Fintype ι] (m : ι → Mode) (T : ℝ≥0) (b : ι → Path)
def endpointMeasure := Measure.pi (fun i => gaussianReal (b i T) ((m i).var T))
def residualMeasure := Measure.pi (fun i => (m i).noiseLaw T)

instance : IsProbabilityMeasure (residualMeasure m T) := by
  unfold residualMeasure
  infer_instance

instance : IsProbabilityMeasure (endpointMeasure m T b) := by
  unfold endpointMeasure
  infer_instance

theorem modes_law :
    MeasurePreserving (fun ω : ι → Ω => ((fun i => (m i).endpoint T (b i) (ω i)),
      fun i => residual ((m i).U T) (ω i))) (Wiener.base ι)
      ((endpointMeasure m T b).prod (residualMeasure m T)) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ Path ι
    (fun i => gaussianReal (b i T) ((m i).var T)) (fun i => (m i).noiseLaw T)).comp
      (measurePreserving_pi (fun _ => gaussianLimit) _ (fun i => (m i).pair_law T (b i)))

theorem weighted (F : (ι → ℝ) × (ι → Path) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : ι → Ω, F ((fun i => (m i).endpoint T (b i) (ω i)),
       fun i => (m i).shifted T (b i) (ω i)) ∂Wiener.base ι) =
     ∫⁻ y, ∫⁻ w, F (y,fun i => (m i).bridge T (b i) (y i) (w i))
       ∂residualMeasure m T ∂endpointMeasure m T b := by
  let G (p : (ι → ℝ) × (ι → Path)) :=
    F (p.1,fun i => (m i).bridge T (b i) (p.1 i) (p.2 i))
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i => ((m i).measurable_bridge T (b i)).comp
    (f:=fun p : (ι → ℝ) × (ι → Path) => (p.1 i,p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))))
  have e := (modes_law m T b).lintegral_comp hG
  rw [lintegral_prod G hG.aemeasurable] at e
  simpa only [G,Mode.rebuild] using e

end RenewableSelfRevision.HistoricalFieldAudit
