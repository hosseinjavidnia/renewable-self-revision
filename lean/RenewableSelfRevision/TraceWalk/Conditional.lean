import RenewableSelfRevision.TraceWalk.Preparation

/-! Conditional probability under a uniformly prepared start and an
independent Brownian path. No mass outside the selected region is sampled. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x G} {γ : ℝ} (hg : Joint.Geometry G γ)
open ProbabilityTheory

theorem prod_real {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (J : Set (α × Ω)) (hj : MeasurableSet J) :
    (μ.prod ν).real J = ∫ x, ν.real (Prod.mk x ⁻¹' J) ∂μ := by
  rw [Measure.real,Measure.prod_apply hj,← integral_toReal
    (measurable_measure_prodMk_left hj).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

omit [DecidableEq κ] in
theorem start_real (J : Set ((ι → ℝ) × C(Time T,ι → ℝ))) (hj : MeasurableSet J) :
    (start D G T).real J = (volume.real G)⁻¹ *
      ∫ x in G, (Wiener.window D T).real (Prod.mk x ⁻¹' J) := by
  rw [start,prod_real (uniform G) (Wiener.window D T) J hj,
    uniform,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

include hg in
omit [DecidableEq κ] in
theorem pass_pos : 0 < (start D G T).real (pass G T) := by
  rw [start_real _ _ (pass_measurable hg)]
  exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos (volume_pos hg).ne' hg.compact.measure_lt_top.ne))
    (reach_integral_pos D hg)

def observed (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (G : Set (ι → ℝ))
    (ht : 0 < T) (i : ι) (ε : ℝ) :=
  (cond (start D G (T+T)) (pass G (T+T))).real (seen (mid ht) i ε)

def ratio (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (G : Set (ι → ℝ)) (T : ℝ) (i : ι) (ε : ℝ) :=
  (∫ x in G ∩ band i ε, reach D G T x ^2) / (∫ x in G, reach D G T x ^2)

variable (hv : ∀ i, 0 < v i) (hD : Diagonal v D) (ht : 0 < T) (i : ι) {ε : ℝ} (he : 0 < ε)
include hg

omit [DecidableEq κ] in
theorem observed_integral :
    observed D G ht i ε =
      (∫ x in G, glance D G ht i ε x) / (∫ x in G, reach D G (T+T) x) := by
  rw [observed,Measure.real,cond_apply (pass_measurable hg),ENNReal.toReal_mul,ENNReal.toReal_inv,
    ← measureReal_def,← measureReal_def,start_real _ _ (pass_measurable hg),
    start_real _ _ ((pass_measurable hg).inter (seen_measurable ..))]
  have hh : volume.real G ≠ 0 :=
    (ENNReal.toReal_pos (volume_pos hg).ne' hg.compact.measure_lt_top.ne).ne'
  change ((volume.real G)⁻¹ * ∫ x in G, reach D G (T+T) x)⁻¹ *
    ((volume.real G)⁻¹ * ∫ x in G, glance D G ht i ε x) = _
  rw [← div_eq_inv_mul,mul_div_mul_left _ _ (inv_ne_zero hh)]

include hv hD ht i in
theorem denominator_pos : 0 < ∫ x in G, reach D G T x ^2 := by
  rw [← denominator D v hv ht hg hD i]
  exact reach_integral_pos D hg

include hv hD he in
theorem observed_eq :
    observed D G ht i ε = ratio D G T i ε := by
  rw [observed_integral D hg ht i,midpoint D v hv ht hg hD i he,
    denominator D v hv ht hg hD i]
  rfl




end RenewableSelfRevision.TraceWalk
