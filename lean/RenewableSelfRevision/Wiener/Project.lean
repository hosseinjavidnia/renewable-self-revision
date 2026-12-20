import RenewableSelfRevision.Wiener.WindowWeight

/-! Marginalization of terminal prices in the joint process. When X reads
only the stock coordinates, translating by X applied to the joint drift
gives the stock path law under a mark price. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ι → ℝ) →L[ℝ] E)
    (X : E →L[ℝ] F) {T : ℝ} (hT : 0 ≤ T)

def project (T : ℝ) (w : C(Time T,E)) : C(Time T,F) :=
  ⟨fun t => X (w t),X.continuous.comp w.continuous⟩

@[fun_prop] theorem project_continuous (T : ℝ) : Continuous (project X T) :=
  ContinuousMap.continuous_postcomp (⟨X,X.continuous⟩ : C(E,F))

theorem project_translate (m : E) (w : C(Time T,E)) :
    project X T (translate T m w) = translate T (X m) (project X T w) := by
  ext t
  simp [project,translate,line,restrictPath]

theorem projected_drift (g : E →L[ℝ] ℝ) (a : F →L[ℝ] ℝ) :
    a (X (drift L g)) =
      ∑ i, g (L (Pi.single i 1)) * a (X (L (Pi.single i 1))) :=
  drift_eval L g (a.comp X)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [DecidableEq ι] in
theorem project_window (T : ℝ) :
    (window L T).map (project X T) = window (X.comp L) T := by
  rw [window,window,law,law,Measure.map_map (project_continuous _ _).measurable
    (restrictPath_measurable _),Measure.map_map
      ((project_continuous _ _).measurable.comp (restrictPath_measurable _)) (path_measurable _),
    Measure.map_map (restrictPath_measurable _) (path_measurable _)]
  rfl

variable [CompleteSpace E]

theorem projected_event (g : E →L[ℝ] ℝ) {A : Set C(Time T,F)} (ha : MeasurableSet A) :
    (∫ w in project X T ⁻¹' A, terminalWeight hT g w ∂window L T) =
      Real.exp (T * (energy L g:ℝ) / 2) *
        (window (X.comp L) T).real (translate T (X (drift L g)) ⁻¹' A) := by
  rw [terminal_event L hT g ((project_continuous X T).measurable ha),← project_window L X,
    Measure.real,Measure.real,Measure.map_apply (project_continuous _ _).measurable
      ((translate_measurable _ _) ha)]
  congr 3
  ext w
  simp only [Set.mem_preimage,project_translate]

theorem projected_log_rate (h : 0 < T) (g : E →L[ℝ] ℝ)
    {A : Set C(Time T,F)} (ha : MeasurableSet A)
    (hp : 0 < (window (X.comp L) T).real (translate T (X (drift L g)) ⁻¹' A)) :
    Real.log (∫ w in project X T ⁻¹' A, terminalWeight h.le g w ∂window L T) / T =
      (energy L g:ℝ) / 2 +
        Real.log ((window (X.comp L) T).real (translate T (X (drift L g)) ⁻¹' A)) / T := by
  rw [projected_event L X h.le g ha,Real.log_mul (Real.exp_pos _).ne' hp.ne',
    Real.log_exp,add_div]
  congr 1
  field_simp

end RenewableSelfRevision.Wiener
