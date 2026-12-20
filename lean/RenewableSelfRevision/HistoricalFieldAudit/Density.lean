import RenewableSelfRevision.HistoricalFieldAudit.Weight

/-! Lebesgue density for the endpoint vector, then the weighted joint law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι] (m : ι → Mode) (T : ℝ≥0)
def density (b y : ι → ℝ) :=
  ∏ i, gaussianPDFReal (b i) ((m i).var T) (y i)

theorem density_pos (ht : 0 < T) (b y) : 0 < density m T b y :=
  Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ ((m i).varPos ht).ne'

theorem density_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => density m T p.1 p.2) := by
  simp only [density,gaussianPDFReal_def]
  fun_prop

theorem density_law (b : ι → Path) (ht : 0 < T) :
    endpointMeasure m T b =
      volume.withDensity (fun y => ENNReal.ofReal (density m T (fun i => b i T) y)) := by
  let f (i : ι) := gaussianPDFReal (b i T) ((m i).var T)
  refine Measure.pi_eq fun s hs => ?_
  let μ (i) := volume.restrict (s i)
  have hi (i) : Integrable (f i) (μ i) := (integrable_gaussianPDFReal _ _).integrableOn
  have hp (i x) : 0 ≤ f i x := gaussianPDFReal_nonneg .. 
  have he (i) : gaussianReal (b i T) ((m i).var T) (s i) =
      ENNReal.ofReal (∫ x, f i x ∂μ i) := by
    rw [gaussianReal_of_var_ne_zero _ ((m i).varPos ht).ne',withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))]
    rfl
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  change (∫⁻ y, ENNReal.ofReal (∏ i, f i (y i))
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Eventually.of_forall fun y => Finset.prod_nonneg (fun i _ => hp i (y i))),
    integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hp i))]
  exact Finset.prod_congr rfl fun i _ => (he i).symm

def joint (b : ι → Path) (F : (ι → ℝ) × (ι → Path) → ℝ≥0∞) (y : ι → ℝ) :=
  ENNReal.ofReal (density m T (fun i => b i T) y) *
    ∫⁻ w, F (y,fun i => (m i).bridge T (b i) (y i) (w i)) ∂residualMeasure m T

theorem weighted_density (b : ι → Path) (ht : 0 < T)
    (F : (ι → ℝ) × (ι → Path) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : ι → Ω, F ((fun i => (m i).endpoint T (b i) (ω i)),
       fun i => (m i).shifted T (b i) (ω i)) ∂Wiener.base ι) =
     ∫⁻ y, joint m T b F y := by
  let G (p : (ι → ℝ) × (ι → Path)) :=
    F (p.1,fun i => (m i).bridge T (b i) (p.1 i) (p.2 i))
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i => ((m i).measurable_bridge T (b i)).comp
    (f:=fun p : (ι → ℝ) × (ι → Path) => (p.1 i,p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))))
  have hd : Measurable (fun y => ENNReal.ofReal (density m T (fun i => b i T) y)) :=
    ((density_cont m T).measurable.comp
      (f:=fun y => ((fun i => b i T),y)) (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [weighted m T b F hF,density_law m T b ht,
    lintegral_withDensity_eq_lintegral_mul _ hd hG.lintegral_prod_right']
  rfl

end RenewableSelfRevision.HistoricalFieldAudit
