import RenewableSelfRevision.HistoricalFieldAudit.Mode
import RenewableSelfRevision.Wiener.Splice

/-! Future innovation independence on the entire deterministic-time past. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory
open scoped NNReal

def raw (ω : Ω) : Path := ⟨fun t => brownian t ω, continuous_brownian ω⟩
@[fun_prop] theorem raw_measurable : Measurable raw :=
  (ContinuousMap.measurable_iff_eval _).mpr measurable_brownian

def scalar : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem raw_law : MeasurePreserving raw gaussianLimit (Wiener.law scalar) := by
  refine ⟨raw_measurable,?_⟩
  have he := measurePreserving_eval (fun _ : Unit => gaussianLimit) ()
  have hz : ∀ᵐ ω ∂gaussianLimit, brownian 0 ω = 0 := by
    have e := (hasLaw_brownian_eval (t:=0)).map_eq
    rw [gaussianReal_zero_var] at e
    have az : ∀ᵐ x ∂gaussianLimit.map (brownian 0), x = 0 := by rw [e]; simp
    exact (ae_map_iff (measurable_brownian 0).aemeasurable (measurableSet_singleton _)).mp az
  rw [← he.map_eq,Measure.map_map raw_measurable he.measurable]
  apply Measure.map_congr
  filter_upwards [he.quasiMeasurePreserving.ae hz] with ω h
  ext s
  change brownian s (ω ()) = brownian s (ω ()) - brownian 0 (ω ())
  change brownian 0 (ω ()) = 0 at h
  rw [h,sub_zero]

theorem raw_indep (s t : ℝ≥0) (h : s ≤ t) :
    IndepFun (Wiener.stopped s ∘ raw) (brownian t - brownian s) gaussianLimit := by
  let f (w : Path) := Wiener.stopped s w
  let g (w : Path) := w t - w s
  have hf : Measurable f := Wiener.stopped_measurable _
  have hg : Measurable g := (Wiener.eval_measurable _).sub (Wiener.eval_measurable _)
  have he : g = (fun w : Path => w (t-s)) ∘ Wiener.after s := by
    ext w
    simp [g,Wiener.after,add_tsub_cancel_of_le h]
  have hi : IndepFun f g (Wiener.law scalar) := by
    rw [he]
    exact (Wiener.split_independent scalar s).comp measurable_id (Wiener.eval_measurable _)
  change IndepFun (f ∘ raw) (g ∘ raw) gaussianLimit
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp raw_measurable).aemeasurable
    (hg.comp raw_measurable).aemeasurable]
  change gaussianLimit.map ((fun w => (f w,g w)) ∘ raw) = _
  rw [← Measure.map_map (hf.prodMk hg) raw_measurable,
    ← Measure.map_map hf raw_measurable,← Measure.map_map hg raw_measurable,
    raw_law.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hi

namespace Mode
variable (m : Mode)

def past (s : ℝ≥0) := (Wiener.stopped (m.U s) ∘ raw : Ω → Path)
@[fun_prop] theorem past_measurable (s : ℝ≥0) : Measurable (m.past s) :=
  (Wiener.stopped_measurable _).comp raw_measurable

def fresh (s h : ℝ≥0) (ω : Ω) := m.Z (s+h) ω - m.c h * m.Z s ω

theorem independent (s h : ℝ≥0) :
    IndepFun (m.past s) (m.fresh s h) gaussianLimit := by
  have e : m.fresh s h = (fun x => m.c (s+h) * x) ∘
      (brownian (m.U (s+h)) - brownian (m.U s)) := by
    ext ω
    simp [fresh,Z]; ring
  rw [e]
  exact (raw_indep _ _ (m.Umono (show s ≤ s + h from le_self_add))).comp measurable_id
    (measurable_const.mul measurable_id)

theorem var_upper (h : ℝ≥0) : (m.var h : ℝ) ≤ m.σ^2 * h := by
  rw [m.var_eq,div_le_iff₀ (by have := m.ha; positivity)]
  have he := Real.add_one_le_exp (-(2*m.a*h))
  calc
    _ ≤ m.σ^2 * (2*m.a*h) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

end Mode
end RenewableSelfRevision.HistoricalFieldAudit
