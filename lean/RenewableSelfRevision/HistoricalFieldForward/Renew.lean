import RenewableSelfRevision.HistoricalFieldForward.Hold

/-! Exact signed remainder after the unweighted frozen-phase trajectory.
Its size is controlled by one candidate event probability. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

def eval (f : H → ℂ) (t : ℝ) (x : H) := ∫ y, f y ∂L.total t x

theorem renew (x : H) (t : ℝ) {f : H → ℂ} (hf : Test f) :
    eval L f t x = L.R x t • f (L.advance x t) +
      ∫ y, eval L f t y ∂L.first t x := by
  have he : L.total t x = L.silent t x + (L.total t ∘ₖ L.first t) x := by
    ext A hA
    rw [Measure.add_apply,Kernel.comp_apply' _ _ _ hA]
    exact L.renew t x hA
  have hi := hf.int (L.total t x)
  rw [he,integrable_add_measure] at hi
  unfold eval
  conv_lhs => rw [he,integral_add_measure hi.1 hi.2]
  rw [silent_test _ _ _ hf,Kernel.integral_comp hi.2]

theorem mass (x : H) (t : ℝ) :
    L.R x t + (L.first t x).real univ = 1 := by
  haveI := finite_first L t x
  have he := L.normalized t x
  rw [L.silent_mass,Interlace.W] at he
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_one,ENNReal.toReal_ofReal (show 0 ≤ L.R x t from (exp_pos _).le)] at hh
  exact hh

theorem difference (x : H) (t : ℝ) {f : H → ℂ} (hf : Test f) :
    eval L f t x - f (L.advance x t) =
      ∫ y, eval L f t y - f (L.advance x t) ∂L.first t x := by
  haveI := finite_first L t x
  have hi : Integrable (eval L f t) (L.first t x) :=
    (hf.apply (L.total t)).int _
  rw [renew _ _ _ hf,integral_sub hi (integrable_const _),integral_const,
    show (L.first t x).real univ = 1-L.R x t from eq_sub_of_add_eq' (mass L x t),
    sub_smul,one_smul]
  abel

theorem bound (x : H) {t : ℝ} (ht : L.now x ≤ t) {f : H → ℂ} (hf : Test f) :
    ‖eval L f t x - f (L.advance x t)‖ ≤ 2*(L.B*(t-L.now x)) := by
  haveI := finite_first L t x
  rw [difference _ _ _ hf]
  refine le_trans (norm_integral_le_of_norm_le_const ?_)
    (mul_le_mul_of_nonneg_left (first_size L x ht) (by norm_num : (0:ℝ) ≤ 2))
  refine Eventually.of_forall fun y => (norm_sub_le _ _).trans ?_
  exact (add_le_add (hf.norm _) (hf.2 _)).trans (by norm_num)

end Hold

end RenewableSelfRevision.HistoricalFieldForward
