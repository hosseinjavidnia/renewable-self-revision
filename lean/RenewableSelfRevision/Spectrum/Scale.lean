import RenewableSelfRevision.Spectrum.Return
import RenewableSelfRevision.Trace.Theorem

/-! Scale region and drift together. This keeps the original dual price
fixed after rescaling, with no interchange of infima and limits. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι S A E : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t a : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "D" => res Q o Y ℓ

def action (G : Set (ι → ℝ)) (m : ι → ℝ) :=
  Joint.loss Q o Y ℓ G m - factor v m

include hg

omit [Fintype ι] in
theorem contracted (ha : 0 < a) (ha' : a < 1) :
    Joint.Geometry (Upper.dilate a G) (a*γ) := by
  refine ⟨?_,Upper.dilate_down ha hg.down,?_,?_,Upper.dilate_nonneg ha hg.nn,
    mul_pos ha hg.pos,?_⟩
  · rw [Upper.dilate_image ha]
    exact hg.convex.smul a
  · rw [Upper.dilate_image ha]
    exact ⟨_,hg.box,rfl⟩
  · rw [Upper.dilate_image ha]
    rintro _ ⟨x,hx,rfl⟩ i
    exact (mul_le_of_le_one_right ha.le (hg.cap x hx i)).trans ha'.le
  · rw [Upper.dilate_image ha]
    exact hg.compact.image (continuous_const.smul continuous_id)

include h

theorem action_scale (ha : 0 < a) (ha' : a < 1) :
    action Q o Y ℓ (Upper.dilate a G) (a⁻¹ • m) = action Q o Y ℓ G m / a^2 := by
  have he : a • payment Q o Y ℓ (a⁻¹ • m) = payment Q o Y ℓ m := by
    ext x
    rw [ContinuousLinearMap.smul_apply,payment,payment,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,rate_apply,rate_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [action,action,resource_loss Q o Y ℓ _ h (contracted hg ha ha'),
    resource_loss Q o Y ℓ _ h hg,Upper.pressure_scale ha _ _ _ _ hg.down hg.nn
      hg.compact.isClosed hg.pos hg.box,he]
  ring

theorem lower_bill (f : Trial G) :
    action Q o Y ℓ G m ≤ bill v m f := by
  have hl := (tilted_limit Q o Y ℓ m h hg).neg
  rw [neg_add,neg_neg,← sub_eq_add_neg] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have ht := test_survival D m h.1 (resource_diagonal Q o Y ℓ h) hg hs f
  have hh := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hh
  rw [← neg_div,div_le_iff₀ hs]
  linarith

end RenewableSelfRevision.Spectrum
