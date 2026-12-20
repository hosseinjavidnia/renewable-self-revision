import RenewableSelfRevision.Verified.Heat.Majorant
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real

variable {L v : ℝ} (h : 0 < L) (f : Data L)

theorem kernel_integrable (v x : ℝ) :
    Integrable fun y => f (fold h y)*kernel v x y := by
  by_cases hv : 0 < v
  · have eq : kernel v x = gaussianPDFReal x v.toNNReal := funext (kernel_eq hv x)
    rw [eq]
    exact (integrable_gaussianPDFReal _ _).bdd_mul
      (f.continuous.comp (fold_cont h)).aestronglyMeasurable
      ⟨‖f‖,fun _ => f.norm_coe_le_norm _⟩
  have hh : √(2*π*v) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hv))
  simp [kernel,hh]

def convolution (hl : 0 < L) (g : Data L) (v x : ℝ) :=
  ∫ y, g (fold hl y) * kernel v x y

theorem conv_eq (hv : 0 < v) (x : ℝ) :
    convolution h f v x = average h v.toNNReal f x := by
  have hm := gaussianReal_map_const_add (μ:=0) (v:=v.toNNReal) x
  rw [zero_add] at hm
  have hc : Continuous (fun z => f (fold h z)) := f.continuous.comp (fold_cont h)
  unfold average
  rw [← integral_map (μ:=gaussianReal 0 v.toNNReal) (φ:=fun z => x+z) (by fun_prop)
    hc.aestronglyMeasurable,hm,integral_gaussianReal_eq_integral_smul
      (show v.toNNReal ≠ 0 from (Real.toNNReal_pos.mpr hv).ne')]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [smul_eq_mul,kernel_eq hv,mul_comm]

theorem diff_under {x r : ℝ} {a b : ℝ → ℝ → ℝ} {M : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hi : Integrable fun y => f (fold h y)*a x y)
    (ha : ∀ t, Continuous (a t)) (hb : Continuous (b x))
    (hD : ∀ t ∈ Metric.ball x r, ∀ y, HasDerivAt (fun s => a s y) (b t y) t)
    (hm : ∀ t ∈ Metric.ball x r, ∀ y, ‖b t y‖ ≤ majorant v M y) :
    Integrable (fun y => f (fold h y)*b x y) ∧
    HasDerivAt (fun t => ∫ y, f (fold h y)*a t y) (∫ y, f (fold h y)*b x y) x := by
  have hc : Continuous (fun y => f (fold h y)) := f.continuous.comp (fold_cont h)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t y => f (fold h y)*a t y) (F':=fun t y => f (fold h y)*b t y)
    hr (Eventually.of_forall fun t => (hc.mul (ha t)).aestronglyMeasurable)
    hi (hc.mul hb).aestronglyMeasurable ?_ ((majorant_integrable hv M).const_mul ‖f‖)
    (Eventually.of_forall fun y t ht => (hD t ht y).const_mul (f (fold h y)))
  refine Eventually.of_forall fun y t ht => ?_
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (hm t ht y) (norm_nonneg _) (norm_nonneg _)

theorem ball_abs {x t : ℝ} (ht : t ∈ Metric.ball x 1) : |t| ≤ |x|+1 := by
  rw [Metric.mem_ball,Real.dist_eq] at ht
  exact (by linarith [abs_sub_abs_le_abs_sub t x])

theorem diff_x (hv : 0 < v) (x : ℝ) :
    Integrable (fun y => f (fold h y)*slope v x y) ∧
    HasDerivAt (convolution h f v) (∫ y, f (fold h y)*slope v x y) x := by
  exact diff_under h f (a:=kernel v) (b:=slope v) (M:=|x|+1) hv zero_lt_one
    (kernel_integrable h f v x) (by intro t; unfold kernel; fun_prop)
    (by unfold slope kernel; fun_prop) (fun t _ y => kernel_x hv t y)
    (fun t ht y => major_slope y hv (by linarith) (by linarith) (ball_abs ht))

theorem diff_xx (hv : 0 < v) (x : ℝ) :
    HasDerivAt (deriv (convolution h f v)) (∫ y, f (fold h y)*curve v x y) x := by
  have H := (diff_under h f (a:=slope v) (b:=curve v) (M:=|x|+1) hv zero_lt_one
    (diff_x h f hv x).1 (by intro t; unfold slope kernel; fun_prop)
    (by unfold curve kernel; fun_prop) (fun t _ y => slope_x hv t y)
    (fun t ht y => major_curve y hv (by linarith) (by linarith) (ball_abs ht))).2
  exact H.congr_of_eventuallyEq (Eventually.of_forall fun t => (diff_x h f hv t).2.deriv)

theorem diff_v (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun w => convolution h f w x)
      ((2:ℝ)⁻¹ * deriv (deriv (convolution h f v)) x) v := by
  rw [(diff_xx h f hv x).deriv,← integral_const_mul]
  have bd (w : ℝ) (hw : w ∈ Metric.ball v (v/2)) : v/2 ≤ w ∧ w ≤ 2*v := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hw
    constructor <;> linarith
  have hh := (diff_under h f (a:=fun w => kernel w x) (b:=fun w y => 2⁻¹ * curve w x y)
    (M:=|x|) hv (show 0 < v/2 by positivity)
    (kernel_integrable h f v x) (by intro w; unfold kernel; fun_prop)
    (by unfold curve kernel; fun_prop)
    (fun w hw y => kernel_v (show 0 < w by linarith [(bd w hw).1]) x y)
    (fun w hw y => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
        (major_curve y hv (bd w hw).1 (bd w hw).2 le_rfl))).2
  simp_rw [mul_left_comm (f (fold h _)) (2⁻¹ : ℝ)] at hh
  exact hh

end RenewableSelfRevision.Neumann

