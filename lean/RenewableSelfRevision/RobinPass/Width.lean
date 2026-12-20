import RenewableSelfRevision.RobinPass.Scalar

/-! Scale one resource in space before applying Brownian scaling in time. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient Service Upper MeasureTheory Filter Topology
variable {σ w T : ℝ} (hσ : 0 < σ) (hw : 0 < w)

def interval (w : ℝ) := dilate w (box Unit)

include hw in
theorem interval_start : (fun _ => w) ∈ interval w := by
  rw [interval,dilate_image hw]
  exact ⟨_,box_geometry.box,by ext; simp⟩

theorem interval_closed (w : ℝ) : IsClosed (interval w) :=
  dilate_closed box_geometry.compact.isClosed

include hσ in
theorem reflection_smul (v : C(Time T,ℝ)) (t : Time T) :
    reflectionAt 0 (project (σ • X) T v) t = σ • reflectionAt 0 (project X T v) t := by
  funext j
  have he : Set.range (fun s : Set.Iic t => project (σ • X) T v s.val j) =
      (fun r => (σ⁻¹)⁻¹ * r) '' Set.range (fun s : Set.Iic t => project X T v s.val j) := by
    rw [inv_inv,← Set.range_comp]
    rfl
  have h := reflected_div (inv_pos.mpr hσ) (prefix_bounded _ t j) (prefix_bounded _ t j)
    he (project X T v t j)
  rw [inv_inv] at h
  exact h

include hσ in
theorem event_smul (w T : ℝ) :
    project (σ • X) T ⁻¹' reflectedEvent T (interval w) 0 =
      project X T ⁻¹' reflectedEvent T (interval (w/σ)) 0 := by
  ext v
  simp only [Set.mem_preimage,reflectedEvent,Set.mem_setOf_eq,interval,dilate,
    reflection_smul hσ,smul_smul,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm (w⁻¹) σ]

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)

include hw in
theorem interval_limit :
    Tendsto (fun t => Real.log (fullMass R (interval w) D g t) / t) atTop
      (𝓝 (fullPressure R (interval w) D g)) :=
  full_limit R _ D g (dilate_down hw box_geometry.down) (dilate_nonneg hw box_geometry.nn)
    (interval_closed w) hw (interval_start hw)

include hw hσ in
theorem pressure_smul (b : ℝ) :
    fullPressure (σ • X) (interval w) L (price b) =
      fullPressure X (box Unit) L (price (w/σ*b)) / (w/σ)^2 := by
  have he : fullPressure (σ • X) (interval w) L (price b) =
      fullPressure X (interval (w/σ)) L (price b) := by
    apply tendsto_nhds_unique (interval_limit hw _ _ _)
    refine Tendsto.congr' ?_ (interval_limit (div_pos hw hσ) X L (price b))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [full_eq _ _ _ _ ht.le (interval_closed _),full_eq _ _ _ _ ht.le (interval_closed _)]
    simp only [brownianMass,event_smul hσ]
  have hg := box_geometry (κ:=Unit)
  rw [he,interval,pressure_scale (div_pos hw hσ) X _ L _ hg.down hg.nn hg.compact.isClosed
    hg.pos hg.box,price,price,smul_smul]

end RenewableSelfRevision.RobinPass
