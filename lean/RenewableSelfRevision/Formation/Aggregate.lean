import RenewableSelfRevision.Renewal.Kernels
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Formation

variable {S : Type} [MeasurableSpace S] {Y : Type} [Fintype Y]

/-- At the common observation time every retained state has a measurable
code. Unobserved continuous data are allowed within a code. -/
structure Record (S : Type) [MeasurableSpace S] (Y : Type) where
  tag : S → Y
  decode : Y → S
  onto : ∀ i, tag (decode i) = i
  meas : ∀ i, MeasurableSet {x | tag x = i}

namespace Record

def row (c : Record S Y) (μ : Measure S) (i : Y) := μ {x | c.tag x = i}

def matrix (c : Record S Y) (K : Kernel S S) : Matrix Y Y ℝ≥0∞ :=
  fun i j => c.row (K (c.decode i)) j

/-- Each kernel may already be restricted to a particular tag of
service, change or validation. -/
def respects (c : Record S Y) (K : Kernel S S) :=
  ∀ x y, c.tag x = c.tag y → c.row (K x) = c.row (K y)

theorem split (c : Record S Y) (μ : Measure S) (f : S → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑ i, ∫⁻ x in {x | c.tag x = i}, f x ∂μ := by
  let t : Y → Set S := fun i => {x | c.tag x = i}
  have hu : (⋃ i ∈ Finset.univ, t i) = univ := by ext; simp [t]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset Y)) t := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  rw [← lintegral_biUnion_finset (t := t) hd (fun i _ => c.meas i), hu,
    Measure.restrict_univ]

theorem total (c : Record S Y) (μ : Measure S) :
    μ univ = ∑ i, c.row μ i := by
  simpa [row, lintegral_const, Measure.restrict_apply] using c.split μ (fun _ => 1)

theorem advance (c : Record S Y) (μ : Measure S) (K : Kernel S S) (h : c.respects K) :
    c.row (K ∘ₘ μ) = c.row μ ᵥ* c.matrix K := by
  ext j
  rw [row, Measure.bind_apply (c.meas j) K.measurable.aemeasurable, c.split]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, row, ← setLIntegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := μ) (c.meas i)] with x hx
  exact congrFun (h x (c.decode i) (hx.trans (c.onto i).symm)) j

end Record
end RenewableSelfRevision.Formation

namespace RenewableSelfRevision.Formation.Record
variable {S : Type} [MeasurableSpace S] {Y : Type} [Fintype Y]

/-- Every representation of a one-step marginal on all initial rows
requires the same fibrewise condition. -/
theorem iff (c : Record S Y) (K : Kernel S S) :
    c.respects K ↔ ∃ M : Matrix Y Y ℝ≥0∞, ∀ μ, c.row (K ∘ₘ μ) = c.row μ ᵥ* M := by
  refine ⟨fun h => ⟨_, fun μ => c.advance μ K h⟩, ?_⟩
  rintro ⟨M, h⟩ x y hxy
  have he : c.row (Measure.dirac x) = c.row (Measure.dirac y) := by
    ext i
    rw [row, row, Measure.dirac_apply' _ (c.meas i), Measure.dirac_apply' _ (c.meas i)]
    simp [Set.indicator]
    split_ifs <;> first | rfl | exfalso; solve | grind
  have hx := h (Measure.dirac x)
  have hy := h (Measure.dirac y)
  rw [Measure.dirac_bind K.measurable, he] at hx
  rw [Measure.dirac_bind K.measurable] at hy
  exact hx.trans hy.symm

theorem stationary [DecidableEq Y] (c : Record S Y) (μ : Measure S) (K : Kernel S S)
    (h : c.respects K) (n : ℕ) :
    c.row (Renewal.advance (List.replicate n K) μ) =
    c.row μ ᵥ* (c.matrix K)^n := by
  induction n generalizing μ with
  | zero => simp [Renewal.advance]
  | succ n ih =>
    rw [List.replicate_succ, Renewal.advance, ih, c.advance _ _ h, vecMul_vecMul, pow_succ']

/-- The probability of a service cohort, summed over all candidate
layouts. Founding and commissioning are subkernels. -/
theorem whole [DecidableEq Y] {D : Type*} [Fintype D]
    (c : Record S Y) (π : D → ℝ≥0∞) (μ : D → Measure S)
    (B U K : D → Kernel S S)
    (hb : ∀ i, c.respects (B i)) (hu : ∀ i, c.respects (U i))
    (hk : ∀ i, c.respects (K i)) (n : ℕ) :
    (∑ i, π i * (Renewal.advance (B i :: U i :: List.replicate n (K i)) (μ i)) univ)
      = ∑ i, π i * (∑ j, (c.row (μ i) ᵥ* c.matrix (B i) ᵥ* c.matrix (U i) ᵥ*
        (c.matrix (K i))^n) j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.total, Renewal.advance, Renewal.advance, c.stationary _ _ (hk i),
    c.advance _ _ (hu i), c.advance _ _ (hb i)]

end RenewableSelfRevision.Formation.Record
