import RenewableSelfRevision.Kinetic.Catalyst
import RenewableSelfRevision.Predictor.Uniform
import RenewableSelfRevision.Learning.Precision

/-! A charged two-clock observation consists of a timed acceptance region
and two conditional laws. The acceptance region may encode a pre-sampled
external censor, but it is the same for either unrevealed mark. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor First Set Real Filter Topology MeasureTheory
open scoped Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} {k b : ℝ}

structure Observation (μ : Measure Ω) (F : Filtration ℕ m) (k b : ℝ) where
  positive : ℕ → Set Ω
  complete : ℕ → Set Ω
  time : ℕ → Ω → Set ℝ
  active : 0 ≤ k
  waste : 0 < b
  stored : ∀ i, positive i ⊆ complete i
  receipt : ∀ i, MeasurableSet[F (i+1)] (positive i)
  paid : ∀ i, MeasurableSet[F (i+1)] (complete i)
  shutter : ∀ i ω, MeasurableSet (time i ω)
  laws : ∀ i, ∀ A : Set Ω, MeasurableSet[F i] A →
    ∀ H : Ω → ℝ, Measurable[F i] H → (∃ B : ℝ, ∀ ω, |H ω| ≤ B) →
    (∫ ω in A, H ω * ((positive i).indicator 1 ω) ∂μ) =
      (∫ ω in A, H ω * (First.law k b).real (First.take k b (time i ω)) ∂μ) ∧
    (∫ ω in A, H ω * ((complete i).indicator 1 ω) ∂μ) =
      (∫ ω in A, H ω * (First.law k b).real (ring k b (time i ω)) ∂μ)

namespace Observation
variable [IsProbabilityMeasure μ] (T : Observation μ F k b)

theorem weighted (i : ℕ) (A : Set Ω) (ha : MeasurableSet[F i] A)
    (H : Ω → ℝ) (hh : Measurable[F i] H) (hb : ∃ B : ℝ, ∀ ω, |H ω| ≤ B) :
    (∫ ω in A, H ω * ((T.complete i).indicator 1 ω *
      ((T.positive i).indicator 1 ω - mark k b)) ∂μ) = 0 := by
  have he (ω) : H ω * ((T.complete i).indicator 1 ω * ((T.positive i).indicator 1 ω - mark k b)) =
      H ω * (T.positive i).indicator 1 ω - mark k b * (H ω * (T.complete i).indicator 1 ω) := by
    by_cases h : ω ∈ T.positive i
    · simp [h,T.stored i h]
      ring
    simp [h]
    ring
  have hi (S : Set Ω) (hs : MeasurableSet[F (i+1)] S) :
      Integrable (fun ω => H ω * S.indicator 1 ω) (μ.restrict A) := by
    refine ((integrable_const (1:ℝ)).indicator (F.le (i+1) _ hs)).bdd_mul
      ((hh.mono (F.le i) le_rfl).aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using hb
  obtain ⟨hl,hr⟩ := T.laws i A ha H hh hb
  simp_rw [he]
  rw [integral_sub (hi _ (T.receipt _)) ((hi _ (T.paid _)).const_mul _),
    integral_const_mul,hl,hr,←integral_const_mul,sub_eq_zero]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [winning T.active T.waste.le (T.shutter i ω),
    completion T.active T.waste.le (add_pos_of_nonneg_of_pos T.active T.waste) (T.shutter i ω)]
  ring

def experiment : Assay μ F where
  bit i := (T.positive i).indicator 1
  paid i := (T.complete i).indicator 1
  p _ _ := mark k b
  binary i ω := by by_cases h : ω ∈ T.positive i <;> simp [h]
  scored i ω := by by_cases h : ω ∈ T.complete i <;> simp [h]
  rate _ _ := ⟨(mark_range T.active T.waste).1,(mark_range T.active T.waste).2.le⟩
  observed i := (@measurable_one ℝ Ω _ (F (i+1)) _).indicator (T.receipt i)
  completion i := (@measurable_one ℝ Ω _ (F (i+1)) _).indicator (T.paid i)
  expected _ := measurable_const
  centered := T.weighted

theorem mean {n : ℕ} {ω : Ω} (hn : 0 < count T.experiment n ω) :
    average T.experiment n ω = mark k b :=
  average_const _ hn (fun _ _ _ => rfl)

end Observation
end RenewableSelfRevision.Kinetic
