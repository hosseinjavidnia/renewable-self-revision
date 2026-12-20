import RenewableSelfRevision.Wiener.Chord
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal

abbrev Time (T : ℝ) := Set.Icc (0:ℝ) T

def timePoint {T : ℝ} (t : Time T) : ℝ≥0 := ⟨t.val,t.property.1⟩

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

def restrictPath (T : ℝ) (w : C(ℝ≥0,E)) : C(Time T,E) :=
  ⟨fun t => w (timePoint t),w.continuous.comp (by unfold timePoint; fun_prop)⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

@[fun_prop] theorem restrictPath_measurable (T : ℝ) : Measurable (restrictPath (E:=E) T) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => eval_measurable _

variable [NormedSpace ℝ E] (L : (ι → ℝ) →L[ℝ] E)
def window (T : ℝ) : Measure C(Time T,E) := (law L).map (restrictPath T)

instance (T : ℝ) : IsProbabilityMeasure (window L T) :=
  Measure.isProbabilityMeasure_map (restrictPath_measurable T).aemeasurable

def windowProbability (T : ℝ) : ProbabilityMeasure C(Time T,E) :=
  ⟨window L T,inferInstance⟩

theorem window_law (T : ℝ) : HasLaw (restrictPath T) (window L T) (law L) :=
  ⟨(restrictPath_measurable T).aemeasurable,rfl⟩

theorem window_start {T : ℝ} (ht : 0 ≤ T) :
    ∀ᵐ w ∂window L T, w ⟨0,le_refl _,ht⟩ = 0 := by
  apply (ae_map_iff (restrictPath_measurable _).aemeasurable
    (measurableSet_eq_fun ((ContinuousMap.measurable_iff_eval id).mp
      measurable_id _) measurable_const)).mpr
  exact starts_zero L

variable [CompleteSpace E]

theorem windows_product (T U : ℝ) :
    (law L).map (fun w => (restrictPath T w, restrictPath U (after T.toNNReal w))) =
      (window L T).prod (window L U) := by
  have e : restrictPath (E:=E) T ∘ stopped T.toNNReal = restrictPath T := by
    funext w
    ext t
    have h : timePoint t ≤ T.toNNReal :=
      NNReal.coe_le_coe.mp (t.property.2.trans (Real.le_coe_toNNReal _))
    simp [restrictPath,stopped,min_eq_left h]
  have h := congrArg (Measure.map (Prod.map (restrictPath (E:=E) T) (restrictPath (E:=E) U)))
    (split_law L T.toNNReal)
  rw [Measure.map_map ((restrictPath_measurable _).prodMap (restrictPath_measurable _))
        ((stopped_measurable _).prodMk (after_measurable _)),
      ← Measure.map_prod_map _ _ (restrictPath_measurable _) (restrictPath_measurable _),
      Measure.map_map (restrictPath_measurable _) (stopped_measurable _),e] at h
  have eq (w : C(ℝ≥0,E)) : restrictPath T (stopped T.toNNReal w) = restrictPath T w :=
    congrFun e w
  simpa only [window,Function.comp_def,Prod.map_apply,eq] using h

def segment (x : E) : C(Time 1,E) := restrictPath 1 (line x)

theorem ball_pos (v : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < (window L 1).real (Metric.ball (segment (L v)) ε) := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  apply ne_of_gt
  rw [window,Measure.map_apply (restrictPath_measurable _) Metric.isOpen_ball.measurableSet]
  apply lt_of_lt_of_le (tube_pos L v he)
  apply measure_mono
  intro w hw
  change dist (restrictPath 1 w) (segment (L v)) < ε
  rw [ContinuousMap.dist_lt_iff he]
  intro t
  rw [dist_eq_norm]
  exact hw (timePoint t) (NNReal.coe_le_coe.mp (by simpa [timePoint] using t.property.2))

end RenewableSelfRevision.Wiener
