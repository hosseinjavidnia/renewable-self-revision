import RenewableSelfRevision.HistoricalFieldForward.Forward
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι]
local notation "Y" => ι → ℝ

def W (ξ y : Y) := ∏ j, wave (ξ j) (y j)
def FT (f : (Y) → ℝ) (ξ : Y) := ∫ y, f y • W ξ y

theorem nice (ξ : Y) : Continuous (W ξ) := by unfold W wave; fun_prop
theorem modulus (ξ y : Y) : ‖W ξ y‖ = 1 := by simp [W,norm_prod,norm_wave]

theorem finite {f : (Y) → ℝ} (hf : Integrable f) (ξ : Y) :
    Integrable (fun y => f y • W ξ y) :=
  hf.mono (hf.aestronglyMeasurable.smul (nice ξ).aestronglyMeasurable)
    (Eventually.of_forall fun y => by simp [modulus])

theorem subtract {f g : (Y) → ℝ} (hf : Integrable f) (hg : Integrable g) (ξ : Y) :
    FT (f-g) ξ = FT f ξ - FT g ξ := by
  simp only [FT,Pi.sub_apply,sub_smul,integral_sub (finite hf ξ) (finite hg ξ)]

theorem unique {f : (Y) → ℝ} (hc : Continuous f) (hi : Integrable f)
    (he : ∀ ξ, FT f ξ = 0) : f = 0 := by
  classical
  let pos (h : (Y) → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (h y))
  have fin {h : (Y) → ℝ} (hh : Integrable h) : IsFiniteMeasure (pos h) :=
    isFiniteMeasure_withDensity (by
      simp only [show (fun y => ENNReal.ofReal (h y)) =
        fun y => ENNReal.ofReal (max (h y) 0) from by ext y; simp]
      exact (lintegral_ofReal_ne_top_iff_integrable hh.pos_part.aestronglyMeasurable
        (Eventually.of_forall fun y => le_max_right _ _)).mpr hh.pos_part)
  haveI := fin hi
  haveI := fin hi.neg
  have hl : pos f = pos (-f) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let ξ (j : ι) := L (Pi.single j 1)
    have hw (y : Y) : Complex.exp (↑(L y) * Complex.I) = W ξ y := by
      have hh : L y = ∑ i, ξ i * y i := by
        conv_lhs => rw [← Finset.univ_sum_single y,map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hh : Pi.single j (y j) = y j • (Pi.single j 1 : Y) := by
          rw [← Pi.single_smul,smul_eq_mul,mul_one]
        rw [hh,map_smul,smul_eq_mul,mul_comm]
      rw [hh]
      simp only [W,wave,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,Complex.ofReal_mul]
    have hn (h : (Y) → ℝ) (hm : Measurable h) :
        charFunDual (pos h) L = FT (fun y => max (h y) 0) ξ := by
      unfold pos
      rw [charFunDual_apply,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [FT,hw,ENNReal.toReal_ofReal']
    rw [hn _ hc.measurable,hn (-f) hc.neg.measurable,← sub_eq_zero,Pi.neg_def,
      ← subtract hi.pos_part hi.neg_part]
    simpa [Pi.sub_def,max_zero_sub_max_neg_zero_eq_self] using he ξ
  have hh := (withDensity_eq_iff_of_sigmaFinite hc.measurable.ennreal_ofReal.aemeasurable
    hc.neg.measurable.ennreal_ofReal.aemeasurable).mp hl
  apply (Continuous.ae_eq_iff_eq volume hc continuous_zero).mp
  filter_upwards [hh] with y hy
  have h := congrArg ENNReal.toReal hy
  simp only [ENNReal.toReal_ofReal'] at h
  exact (max_zero_sub_max_neg_zero_eq_self _).symm.trans (sub_eq_zero.mpr h)

end PDE

end RenewableSelfRevision.HistoricalFieldForward
