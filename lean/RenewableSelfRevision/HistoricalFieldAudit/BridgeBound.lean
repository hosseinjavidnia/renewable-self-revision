import RenewableSelfRevision.HistoricalFieldAudit.Density
import RenewableSelfRevision.HistoricalFieldAudit.Uniform

/-! Quantitative control of the fixed-schedule bridge on the endpoint cube. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι] (m : ι → Mode) (T : ℝ≥0)

def boxDensity (B : ι → ℝ) :=
  density m T (fun _ => 0) (fun i => 1 + B i)

theorem box_lower {b B y : ι → ℝ} (hb : ∀ i, |b i| ≤ B i) (hy : ∀ i, |y i| ≤ 1) :
    boxDensity m T B ≤ density m T b y := by
  apply Finset.prod_le_prod (fun i _ => gaussianPDFReal_nonneg ..)
  intro i _
  have h : |y i-b i| ≤ 1+B i := (abs_sub ..).trans (add_le_add (hy i) (hb i))
  have hs : (y i - b i)^2 ≤ (1+B i)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [gaussianPDFReal_def,sub_zero]
  gcongr

def residuals (ω : Wiener.Sample ι) (i : ι) := residual ((m i).U T) (ω i)

theorem residual_law : MeasurePreserving (residuals m T) (Wiener.base ι) (residualMeasure m T) :=
  measurePreserving_pi (fun _ => gaussianLimit) (fun i => (m i).noiseLaw T)
    (f:=fun i => residual ((m i).U T)) (fun _ => ⟨residual_measurable _,rfl⟩)

def bridgeRadius (B : ι → ℝ) (i : ι) :=
  B i + (2 * ((m i).σ * width (Fintype.card ι) T) + (1+B i))

theorem bridge_bound {B y : ι → ℝ} (b : ι → Path)
    (hb : ∀ i s, s ≤ T → |b i s| ≤ B i) (hy : ∀ i, |y i| ≤ 1)
    {ω : Wiener.Sample ι} (hw : ω ∈ safe m T) (i : ι) (s : ℝ≥0) :
    |(m i).bridge T (b i) (y i) (residuals m T ω i) s| ≤ bridgeRadius m T B i := by
  let t := min s T
  have ht : t ≤ T := min_le_right ..
  have e := (m i).reconstruct T ht (ω i)
  have hc := (m i).coeff_bounds T ht
  have h₁ (z : ℝ) : |(m i).coeff T t*z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have h₂ : |(m i).c t * residuals m T ω i ((m i).U t)| ≤
      2 * ((m i).σ * width (Fintype.card ι) T) := by
    rw [show (m i).c t * residuals m T ω i ((m i).U t) =
       (m i).Z t (ω i) - (m i).coeff T t * (m i).Z T (ω i) from eq_sub_of_add_eq e,two_mul]
    exact (abs_sub ..).trans (add_le_add (hw i t ht) ((h₁ _).trans (hw i T le_rfl)))
  exact (abs_add_le ..).trans (add_le_add (hb i t ht) ((abs_add_le ..).trans
    (add_le_add h₂ ((h₁ _).trans ((abs_sub ..).trans (add_le_add (hy i) (hb i T le_rfl)))))))

theorem joint_lower [Nonempty ι] (ht : 0 < T) {B y : ι → ℝ} (b : ι → Path)
    (hb : ∀ i s, s ≤ T → |b i s| ≤ B i) (hy : ∀ i, |y i| ≤ 1)
    (F : (ι → ℝ) × (ι → Path) → ℝ≥0∞) (hf : Measurable F) {d : ℝ≥0∞}
    (hF : ∀ v : ι → Path, (∀ i s, |v i s| ≤ bridgeRadius m T B i) → d ≤ F (y,v)) :
    ENNReal.ofReal (boxDensity m T B) * (d * ENNReal.ofReal (3/4)) ≤ joint m T b F y := by
  let G (w : ι → Path) := F (y,fun i => (m i).bridge T (b i) (y i) (w i))
  have hg : Measurable G := hf.comp (measurable_const.prodMk
    (measurable_pi_iff.mpr fun i => ((m i).measurable_bridge T (b i)).comp
      (f:=fun w : ι → Path => (y i,w i)) (measurable_const.prodMk (measurable_pi_apply i))))
  have he : ENNReal.ofReal (3/4) ≤ Wiener.base ι (safe m T) := by
    have hu := ENNReal.ofReal_le_ofReal (safety m T ht)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (box_lower m T (fun i => hb i T le_rfl) hy)) ?_
  change _ ≤ ∫⁻ w, G w ∂residualMeasure m T
  rw [← (residual_law m T).lintegral_comp hg]
  refine (mul_le_mul' le_rfl he).trans ?_
  rw [← lintegral_indicator_const (safe_meas m T)]
  refine lintegral_mono fun ω => ?_
  by_cases hw : ω ∈ safe m T
  · rw [indicator_of_mem hw]
    exact hF _ (bridge_bound m T b hb hy hw)
  rw [indicator_of_notMem hw]
  exact zero_le _

end RenewableSelfRevision.HistoricalFieldAudit
