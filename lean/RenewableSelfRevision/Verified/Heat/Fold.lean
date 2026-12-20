import RenewableSelfRevision.HistoricalFieldClosure.Background
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Reflected displacement on a bounded interval and its Gaussian action.
The interval is folded at the endpoints by the norm on the doubled circle. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal

abbrev Segment (L : ℝ) := Icc (0:ℝ) L
abbrev Data (L : ℝ) := Profile (Segment L)

variable {L : ℝ}
def fold (h : 0 < L) (x : ℝ) : Segment L :=
  ⟨‖(x : AddCircle (2*L))‖,norm_nonneg _,by
    have hh := AddCircle.norm_le_half_period (2*L) (x:=(x:AddCircle (2*L))) (by positivity)
    rw [abs_of_pos (by positivity : 0 < 2 * L)] at hh
    linarith⟩

variable (h : 0 < L)
theorem fold_cont : Continuous (fold h) :=
  ((AddCircle.continuous_mk' (2*L)).norm).subtype_mk _

@[simp] theorem fold_id (x : Segment L) : fold h x = x := by
  apply Subtype.ext
  change ‖((x : ℝ) : AddCircle (2*L))‖ = (x : ℝ)
  rw [(AddCircle.norm_coe_eq_abs_iff (2*L) (by positivity)).mpr,abs_of_nonneg x.property.1]
  rw [abs_of_nonneg x.property.1,abs_of_pos (by positivity : 0 < 2*L)]
  linarith [x.property.2]

theorem fold_neg (x : ℝ) : fold h (-x) = fold h x := by
  apply Subtype.ext
  simp only [fold,AddCircle.coe_neg,norm_neg]

theorem fold_period (x : ℝ) : fold h (x + 2*L) = fold h x := by
  apply Subtype.ext
  simp only [fold,AddCircle.coe_add_period]

theorem fold_rep (x : ℝ) :
    (((fold h x : ℝ)) : AddCircle (2*L)) = (x : AddCircle (2*L)) ∨
    (((fold h x : ℝ)) : AddCircle (2*L)) = -(x : AddCircle (2*L)) := by
  let p := 2*L
  let n : ℤ := round (p⁻¹*x)
  have he : (((n:ℝ)*p : ℝ) : AddCircle p) = 0 :=
    (AddCircle.coe_eq_zero_iff p).mpr ⟨n,by rw [zsmul_eq_mul]⟩
  have hc : (fold h x : ℝ) = |x-(n:ℝ)*p| := AddCircle.norm_eq p
  rw [hc]
  rcases le_total 0 (x-(n:ℝ)*p) with hp|hp
  · left
    rw [abs_of_nonneg hp,AddCircle.coe_sub,he,sub_zero]
  · right
    rw [abs_of_nonpos hp,AddCircle.coe_neg,AddCircle.coe_sub,he,sub_zero]

def average (hl : 0 < L) (v : ℝ≥0) (f : Data L) (x : ℝ) :=
  ∫ z, f (fold hl (x+z)) ∂gaussianReal 0 v

theorem fcont (f : Data L) (x : ℝ) : Continuous (fun z => f (fold h (x+z))) :=
  f.continuous.comp ((fold_cont h).comp (continuous_const.add continuous_id))

theorem integrable (v : ℝ≥0) (f : Data L) (x : ℝ) :
    Integrable (fun z => f (fold h (x+z))) (gaussianReal 0 v) :=
  .of_bound (fcont h f x).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

theorem average_bound (v : ℝ≥0) (f : Data L) (x : ℝ) :
    ‖average h v f x‖ ≤ ‖f‖ := by
  have e := norm_integral_le_of_norm_le_const (μ:=gaussianReal 0 v)
    (f:=fun z => f (fold h (x+z))) (C:=‖f‖)
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  simpa [average,Measure.real] using e

theorem average_scaled (v : ℝ≥0) (f : Data L) (x : ℝ) :
    average h v f x = ∫ z, f (fold h (x+(↑(NNReal.sqrt v):ℝ)*z)) ∂gaussianReal 0 1 := by
  have ha := gaussianReal_map_const_mul (μ:=0) (v:=1) (NNReal.sqrt v)
  have hv : (⟨(↑(NNReal.sqrt v):ℝ)^2,sq_nonneg _⟩ : ℝ≥0) = v := NNReal.sq_sqrt v
  rw [hv,mul_one,mul_zero] at ha
  unfold average
  rw [← ha,integral_map (by fun_prop) (fcont h f x).aestronglyMeasurable]

theorem average_cont (f : Data L) : Continuous fun p : ℝ≥0 × ℝ => average h p.1 f p.2 := by
  simp_rw [average_scaled]
  refine continuous_of_dominated (bound:=fun _ => ‖f‖)
    (fun p => (f.continuous.comp ((fold_cont h).comp (by fun_prop))).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _) ?_
  refine Eventually.of_forall fun z => f.continuous.comp ((fold_cont h).comp ?_)
  exact continuous_snd.add ((NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp continuous_fst)).mul
    continuous_const)

theorem average_scale (v : ℝ≥0) (f : Data L) (x : ℝ) :
    average h v f (fold h x) = average h v f x := by
  rcases fold_rep h x with hx|hx
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => congrArg f (Subtype.ext ?_)
    change ‖(((fold h x:ℝ)+z:ℝ) : AddCircle (2*L))‖ = ‖((x+z:ℝ): AddCircle (2*L))‖
    rw [AddCircle.coe_add,hx,AddCircle.coe_add]
  · have hm : (gaussianReal 0 v).map (fun z => -z) = gaussianReal 0 v := by
      simpa using (gaussianReal_map_neg (μ:=0) (v:=v))
    have hi := integral_map (μ:=gaussianReal 0 v) (φ:=fun z => -z) (by fun_prop)
      (fcont h f x).aestronglyMeasurable
    rw [hm] at hi
    unfold average
    rw [hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => congrArg f (Subtype.ext ?_)
    change ‖(((fold h x:ℝ)+z:ℝ) : AddCircle (2*L))‖ = ‖((x+ -z:ℝ): AddCircle (2*L))‖
    rw [AddCircle.coe_add,hx,AddCircle.coe_add,AddCircle.coe_neg,← norm_neg
      ((x:AddCircle (2*L)) + _),neg_add,neg_neg]

theorem average_sum (v w : ℝ≥0) (f : Data L) (x : ℝ) :
    average h (v+w) f x = ∫ z, average h w f (x+z) ∂gaussianReal 0 v := by
  have he := gaussianReal_conv_gaussianReal (m₁:=0) (m₂:=0) (v₁:=v) (v₂:=w)
  rw [zero_add] at he
  unfold average
  rw [← he, Measure.conv, integral_map (by fun_prop) (fcont h f x).aestronglyMeasurable]
  have hi : Integrable (fun z : ℝ × ℝ => f (fold h (x+(z.1+z.2))))
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) :=
    .of_bound ((fcont h f x).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [integral_prod _ hi]
  simp only [add_assoc]

end RenewableSelfRevision.Neumann

