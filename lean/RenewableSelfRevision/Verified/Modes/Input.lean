import RenewableSelfRevision.Verified.Modes.Application

/-! Any collection of independent ordinary Wiener paths, including canonical inputs. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise
variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]

structure Standard (P : Measure O) (B : O → Path) : Prop where
  eval : ∀ t, Measurable (fun o => B o t)
  start : ∀ᵐ o ∂P, B o 0 = 0
  independent : HasIndepIncrements (fun t o => B o t) P
  normal : ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun o => B o t - B o s) (gaussianReal 0 (t-s)) P

theorem standard_iff (B : O → Path) :
    Standard P B ↔ MeasurePreserving B P BM := by
  constructor
  · intro h
    refine Wiener.identify scalar ((ContinuousMap.measurable_iff_eval _).mpr h.eval)
      h.start (fun r hr n => ?_)
    let f (i : Fin n) (o : O) := B o (r (i.val+1)) - B o (r i.val)
    have hh := h.independent n (fun i => r i.val) (by intro i j hij; exact hr hij)
    have hi : iIndepFun f P := hh.precomp (Fin.castSucc_injective n)
    have hl (i : Fin n) : HasLaw (f i) (gaussianReal 0 (Wiener.dt r i.val)) P :=
      h.normal _ _ (hr (Nat.le_succ i.val))
    have hj := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hl i).aemeasurable)).mp hi
    refine hj.trans (congrArg Measure.pi (funext fun i => ?_))
    rw [(hl i).map_eq,scalar_step]
  intro h
  have he (t : ℝ≥0) : Measurable (fun o => B o t) :=
    (Wiener.eval_measurable t).comp h.measurable
  have hl (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun o => B o t - B o s) (gaussianReal 0 (t-s)) P := by
    rw [← scalar_step]
    exact (Wiener.eval_law scalar hst).comp h.hasLaw
  refine ⟨he,h.quasiMeasurePreserving.ae (Wiener.starts_zero scalar),?_,hl⟩
  intro n r hr
  let f (i : Fin (n+1)) := fun w : Path => w (r i.succ) - w (r i.castSucc)
  have hm (i) : Measurable (f i) := (Wiener.eval_measurable _).sub (Wiener.eval_measurable _)
  have hl' : iIndepFun (fun i => f i ∘ raw) gaussianLimit := hasIndepIncrements_brownian n r hr
  have hi := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hm i).comp raw_measurable).aemeasurable)).mp hl'
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (f:=fun i => f i ∘ B) (fun i => ((hm i).comp h.measurable).aemeasurable)).mpr
  have hj : Measurable (fun w : Path => fun i => f i w) := measurable_pi_iff.mpr hm
  have ee : ∀ {Y : Type _} [MeasurableSpace Y] (F : Path → Y), Measurable F →
      P.map (F ∘ B) = gaussianLimit.map (F ∘ raw) := by
    intro Y _ F hF
    rw [← Measure.map_map hF h.measurable,← Measure.map_map hF raw_measurable,
      h.map_eq,raw_law.map_eq]
    rfl
  exact (ee _ hj).trans (hi.trans (congrArg Measure.pi (funext fun i => (ee _ (hm i)).symm)))

variable {ι : Type*} [Fintype ι] (M : ι → Mode)
structure Inputs (P : Measure O) (B : O → ι → Path) : Prop where
  marginal : ∀ i, Standard P (fun o => B o i)
  independent : iIndepFun (fun i o => B o i) P

theorem input_law {B : O → ι → Path} (h : Inputs P B) :
    MeasurePreserving B P (Noise.law ι) := by
  have hB (i) := (standard_iff _).mp (h.marginal i)
  exact ⟨measurable_pi_iff.mpr (fun i => (hB i).measurable),
    ((iIndepFun_iff_map_fun_eq_pi_map (fun i => (hB i).measurable.aemeasurable)).mp
      h.independent).trans (congrArg Measure.pi (funext fun i => (hB i).map_eq))⟩

theorem input_process {B : O → ι → Path} (h : Inputs P B) :
    P.map (ordinary M ∘ B) = (Noise.law ι).map (installed M) := by
  rw [← Measure.map_map (ordinary_meas M) (input_law h).measurable,
    (input_law h).map_eq,process_law]

theorem input_marks {B : O → ι → Path} (h : Inputs P B) {D : Type*}
    [MeasurableSpace D] {A : O → D} (hA : Measurable A) (hi : IndepFun B A P) :
    MeasurePreserving (fun o => (drivers M (B o),A o)) P ((Noise.law ι).prod (P.map A)) := by
  haveI : IsProbabilityMeasure (P.map A) := ⟨by rw [Measure.map_apply hA .univ]; simp⟩
  exact external M (input_law h) ⟨hA,rfl⟩ hi

end RenewableSelfRevision.Modes

