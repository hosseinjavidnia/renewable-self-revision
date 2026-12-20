import RenewableSelfRevision.Renewal.Kernels
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The restart hypothesis is the single-attempt form of the strong
Markov property at the actual entry time, tested on the inherited state.
No independence between successive trials is imposed. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (K : ℕ → Kernel S S) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)

structure Restart : Prop where
  start : alive 0 = Set.univ
  next : Antitone alive
  active : ∀ n, MeasurableSet (alive n)
  state : ∀ n, Measurable (X n)
  transition : ∀ (n : ℕ) {A C : Set S}, MeasurableSet A → MeasurableSet C →
    μ ((X (n+1) ⁻¹' A) ∩ alive (n+1) ∩ (X n ⁻¹' C)) =
    ∫⁻ ω in alive n ∩ (X n ⁻¹' C), K n (X n ω) A ∂μ

def endLaw (n : ℕ) := (μ.restrict (alive n)).map (X n)
def terms (n : ℕ) := (List.range n).map K
def product (ν : Measure S) (n : ℕ) := Renewal.advance (terms K n) ν

omit [MeasurableSpace Ω] in
theorem append (v w : List (Kernel S S)) (ν : Measure S) :
    Renewal.advance (v++w) ν = Renewal.advance w (Renewal.advance v ν) := by
  induction v generalizing ν with
  | nil => rfl
  | cons a v ih => exact ih _

theorem product_step (ν : Measure S) (n : ℕ) :
    product K ν (n+1) = K n ∘ₘ product K ν n := by
  rw [product,terms,List.range_succ,List.map_append,append]; rfl

variable {μ K X alive}

namespace Restart
variable (h : Restart μ K X alive)
include h

theorem step (n : ℕ) :
    endLaw μ X alive (n+1) = K n ∘ₘ endLaw μ X alive n := by
  ext A hA
  have hh := h.transition n hA MeasurableSet.univ
  rw [preimage_univ,inter_univ,inter_univ] at hh
  rw [endLaw,Measure.map_apply (h.state _) hA,Measure.restrict_apply ((h.state _) hA),
    Measure.bind_apply hA (K n).measurable.aemeasurable, endLaw,
    lintegral_map ((K n).measurable_coe hA) (h.state _)]
  exact hh

theorem endpoints (n : ℕ) :
    endLaw μ X alive n = product K (μ.map (X 0)) n := by
  induction n with
  | zero => rw [endLaw,h.start,Measure.restrict_univ]; rfl
  | succ n ih => rw [h.step,ih,product_step]

theorem probability (n : ℕ) :
    μ (alive n) = product K (μ.map (X 0)) n Set.univ := by
  rw [← h.endpoints,endLaw,Measure.map_apply (h.state _) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem forever [IsFiniteMeasure μ] :
    Tendsto (fun n => product K (μ.map (X 0)) n Set.univ) atTop
      (𝓝 (μ (⋂ n, alive n))) := by
  simp_rw [← h.probability]
  exact tendsto_measure_iInter_atTop (fun i => (h.active i).nullMeasurableSet)
    h.next ⟨0,measure_ne_top μ _⟩

end Restart
end RenewableSelfRevision.Counting
