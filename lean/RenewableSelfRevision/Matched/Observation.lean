import RenewableSelfRevision.Matched.Policy
import Mathlib.MeasureTheory.Constructions.Projective

/-! Marginalization of hidden state, adaptive controls, and infinite records. -/
noncomputable section
namespace RenewableSelfRevision.Matched
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {S T H A O : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace H]
  [MeasurableSpace A] [MeasurableSpace O]
variable {W U : Type*} [MeasurableSpace W] [MeasurableSpace U]
  (P : Plant S A O) (Q : Plant T A O) (p : S → T)

/-- The initial law includes what the observer already knows. -/
def observation (μ : Measure (S × H)) (w : List (Experiment H A O)) (g : H → ℝ≥0∞) :=
  ∫⁻ x, run P (g ∘ Prod.snd) w x ∂μ

variable {μ : Measure (S × H)} {ν : Measure (T × H)}
def Same (μ : Measure (S × H)) (ν : Measure (T × H)) :=
  ∀ (w : List (Experiment H A O)) (g : H → ℝ≥0∞), Measurable g →
    observation P μ w g = observation Q ν w g

theorem projection [IsSFiniteKernel Q] (hp : Projects P Q p)
    (hμ : μ.map (Prod.map p id) = ν) : Same P Q μ ν := by
  intro w g hg
  have hj : Measurable (Prod.map p (id : H → H)) :=
    (hp.measured.comp measurable_fst).prodMk measurable_snd
  have he := project_run P Q hp (hg.comp measurable_snd) w
  rw [observation,observation,← hμ,lintegral_map (run_measurable Q (hg.comp measurable_snd) w) hj]
  exact lintegral_congr_ae (.of_forall fun x => congrFun he x)

variable (C : Plant W A O)

theorem coupled [IsSFiniteKernel P] [IsSFiniteKernel Q]
    {a : W → S} {b : W → T} {τ : Measure (W × H)}
    (hp : Projects C P a) (hq : Projects C Q b)
    (ha : τ.map (Prod.map a id) = μ) (hb : τ.map (Prod.map b id) = ν) :
    Same P Q μ ν := by
  intro w g hg
  exact (projection C P a hp ha w g hg).symm.trans (projection C Q b hq hb w g hg)

theorem reduced [IsSFiniteKernel C]
    {a : S → W} {b : T → W} {τ : Measure (W × H)}
    (hp : Projects P C a) (hq : Projects Q C b)
    (ha : μ.map (Prod.map a id) = τ) (hb : ν.map (Prod.map b id) = τ) :
    Same P Q μ ν := by
  intro w g hg
  exact (projection P C a hp ha w g hg).trans (projection Q C b hq hb w g hg).symm

/-- After finitely many recorded operations, read any selected entries.
The readout may include actions, timing, work paid and counter values. -/
structure Readout (H A O U : Type*) [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace O] [MeasurableSpace U] where
  plan : Finset ℕ → List (Experiment H A O)
  entries : ∀ u : Finset ℕ, H → (u → U)
  measurable : ∀ u, Measurable (entries u)

def generates (μ : Measure (S × H)) (r : Readout H A O U) (law : Measure (ℕ → U)) :=
  ∀ u : Finset ℕ, ∀ b : Set (u → U), MeasurableSet b →
    law.map u.restrict b =
      observation P μ (r.plan u) (fun h => b.indicator (fun _ => 1) (r.entries u h))

theorem histories {r : Readout H A O U} {m n : Measure (ℕ → U)} [IsFiniteMeasure m]
    (hs : Same P Q μ ν) (hm : generates P μ r m) (hn : generates Q ν r n) :
    m = n := by
  let f (u : Finset ℕ) := m.map (u.restrict (π:=fun _ => U))
  haveI : ∀ u, IsFiniteMeasure (f u) := fun _ => Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (μ:=m) (ν:=n) (P:=f) (fun _ => rfl) ?_
  intro u
  ext b hb
  unfold f
  rw [hm u b hb,hn u b hb]
  exact (hs _ _ ((measurable_const.indicator hb).comp (r.measurable u))).symm

end RenewableSelfRevision.Matched
