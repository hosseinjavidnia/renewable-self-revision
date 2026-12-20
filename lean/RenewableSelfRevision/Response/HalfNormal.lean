import RenewableSelfRevision.Response.Mixture
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {z δ w α : ℝ}
namespace Assay
variable {τ n s : ℝ}

def bell (x : ℝ) := exp (-x^2/2)

def cdf (x : ℝ) := (∫ y in Iic x, bell y) / sqrt (2*π)

def halfDensity (τ x : ℝ) := 2/(τ*sqrt (2*π)) * exp (-x^2/(2*τ^2))

def half (τ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun z => ENNReal.ofReal (halfDensity τ z))

theorem density_pos (hτ : 0 < τ) (x : ℝ) : 0 < halfDensity τ x := by
  unfold halfDensity
  positivity

theorem density_measurable (τ : ℝ) :
    Measurable (fun z => ENNReal.ofReal (halfDensity τ z)) := by
  unfold halfDensity
  fun_prop

theorem half_nn (τ : ℝ) : ∀ᵐ z ∂half τ, 0 ≤ z := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact le_of_lt hz

theorem half_integral (hτ : 0 < τ) (f : ℝ → ℝ) :
    ∫ z, f z ∂half τ = ∫ z in Ioi 0, halfDensity τ z * f z := by
  rw [half,integral_withDensity_eq_integral_toReal_smul (density_measurable τ)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (density_pos hτ _).le]

theorem half_probability (hτ : 0 < τ) : IsProbabilityMeasure (half τ) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have hh := half_integral hτ (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,halfDensity] at hh
  rw [hh,integral_const_mul]
  have hu : ∀ z : ℝ, -z^2/(2*τ^2) = -(1/(2*τ^2))*z^2 := by intro z; ring1
  simp_rw [hu]
  rw [integral_gaussian_Ioi,show π/(1/(2*τ^2)) = (2*π)*τ^2 by field_simp,
    sqrt_mul (show 0 ≤ 2*π by positivity),sqrt_sq hτ.le]
  field_simp

theorem band_pos (hτ : 0 < τ) (hδ : 0 < δ) :
    0 < (half τ).real (band δ) := by
  letI := half_probability hτ
  rw [measureReal_def,ENNReal.toReal_pos_iff]
  refine ⟨pos_of_ne_zero ?_,measure_lt_top _ _⟩
  intro hh
  have ha : volume.restrict (Ioi 0) ≪ half τ :=
    withDensity_absolutelyContinuous' (density_measurable τ).aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (density_pos hτ z)).ne')
  have he := ha hh
  have hs : band δ ⊆ Ioi 0 := fun _ hz => lt_of_lt_of_le (by positivity) hz.1
  rw [Measure.restrict_apply (show MeasurableSet (band δ) from measurableSet_Icc),inter_eq_left.mpr hs,band,Real.volume_Icc] at he
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ/2-δ/4)).ne' he

theorem shifted_bell (x : ℝ) :
    (∫ z in Ioi (0:ℝ), bell (z-x)) = ∫ u in Iic x, bell u := by
  have he : (∫ z in Ioi (0:ℝ), bell (z-x)) = ∫ u in Ioi (-x), bell u := by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi,
      ←integral_sub_right_eq_self ((Ioi (-x)).indicator bell) x]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    have hh : z-x ∈ Ioi (-x) ↔ z ∈ Ioi (0:ℝ) := by
      simp only [Set.mem_Ioi]; constructor <;> intro h <;> linarith
    simp [indicator,hh]
  rw [he]
  simpa [bell] using integral_comp_neg_Ioi (-x) bell


theorem complete_square (hτ : 0 < τ) (hn : 0 ≤ n) (s z : ℝ) :
    let a := n+1/τ^2
    halfDensity τ z * evidence s n z =
      (2/(τ*sqrt (2*π))*exp (s^2/(2*a)))*bell (sqrt a*z-s/sqrt a) := by
  let a := n+1/τ^2
  have ha : 0 < a := by unfold a; positivity
  have he : -z^2/(2*τ^2)+(z*s-n*z^2/2) = s^2/(2*a) + -(sqrt a*z-s/sqrt a)^2/2 := by
    rw [sub_sq,mul_pow,div_pow,sq_sqrt ha.le]
    have hq : 2*(sqrt a*z)*(s/sqrt a) = 2*z*s := by field_simp
    rw [hq,show s^2/(2*a) = (s^2/a)/2 by field_simp]
    unfold a
    ring1
  dsimp only [halfDensity,evidence,bell]
  rw [mul_assoc,←exp_add,he,mul_assoc,←exp_add]

def formula (τ n s : ℝ) :=
  let a := n+1/τ^2
  2/(τ*sqrt a)*exp (s^2/(2*a))*cdf (s/sqrt a)

theorem integrated (hτ : 0 < τ) (hn : 0 ≤ n) (s : ℝ) :
    ∫ z, evidence s n z ∂half τ = formula τ n s := by
  let a := n+1/τ^2
  have ha : 0 < a := by unfold a; positivity
  rw [half_integral hτ]
  simp_rw [complete_square hτ hn]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun y => bell (y-s/sqrt a)) 0 (sqrt_pos.mpr ha),
    mul_zero,shifted_bell,smul_eq_mul]
  unfold formula cdf
  dsimp
  unfold a
  ring1

theorem formula_pos (hτ : 0 < τ) (hn : 0 ≤ n) (s : ℝ) :
    0 < formula τ n s := by
  have ha : 0 < n+1/τ^2 := by positivity
  have hc : ∀ x : ℝ, 0 < cdf x := by
    intro x
    apply div_pos _ (by positivity)
    have hi : Integrable bell := by
      convert integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num) using 1
      ext t
      simp only [bell]
      congr 1
      ring1
    rw [setIntegral_pos_iff_support_of_nonneg_ae (f:=bell)
      (Eventually.of_forall fun _ => (exp_pos _).le) hi.integrableOn]
    rw [show Function.support bell = Set.univ by ext; simp [bell],Set.univ_inter,Real.volume_Iic]
    simp
  unfold formula
  exact mul_pos (mul_pos (by positivity) (exp_pos _)) (hc _)

variable (T : Assay μ F)

theorem mix_formula (hτ : 0 < τ) (k : ℕ) (ω : Ω) :
    T.mix (half τ) k ω = formula τ (T.count k ω) (T.total k ω) :=
  integrated hτ (retained_nonneg T.toTrials k ω) _

variable [IsProbabilityMeasure μ]

theorem half_power (hτ : 0 < τ) (hδ : 0 < δ) (hw : 0 < w) (h : T.Drift δ w)
    (hα : 0 < α)
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/(half τ).real (band δ))) ≤ n)
    {v : ℕ → Ω → ℝ} (hv : ∀ k ω, T.count k ω = n → formula τ n (T.total k ω)/2 ≤ v k ω) :
    μ.real (T.miss n (fun k ω => 1/α ≤ v k ω)) ≤ exp (-(n*δ^2/(2*w^2))) := by
  letI := half_probability hτ
  refine T.mix_power _ (half_nn τ) hδ hw h hα (band_pos hτ hδ) hn ?_
  intro k ω he
  rw [T.mix_formula hτ,he]
  exact hv k ω he

theorem half_control (hτ : 0 < τ) (h : T.Null) (ha : 0 < α)
    {v : ℕ → Ω → ℝ} (hv : ∀ k ω, v k ω ≤ formula τ (T.count k ω) (T.total k ω)) :
    μ.real {ω | ∃ n, 1/α ≤ v n ω} ≤ α := by
  letI := half_probability hτ
  refine T.certified _ h (half_nn τ) ha ?_
  intro k ω
  rw [T.mix_formula hτ]
  exact hv k ω


end Assay
end RenewableSelfRevision.Response



