import RenewableSelfRevision.Chamber.Tape
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Disintegration at the first rebuild. A failed or unmarked first
entry cannot be replaced by a later, more convenient observation. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Set
variable {H : Type*}
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Tape
abbrev Outcome (X : Type*) := ℝ × Bool × X
variable (R : Set H) (a : Tape I J O H)

def atGate := (a.stamp a.pivot,a.display a.pivot)

def outcome : Outcome H :=
  let n := a.first R a.pivot
  if a.enters R a.pivot n then
    (a.stamp n - a.stamp a.pivot, decide (a.tag n), a.display n)
  else (0,false,a.display a.pivot)

def accept (A : Set H) (t : ℝ) : Set (Outcome H) :=
  {z | z.1 ≤ t ∧ z.2.1 = true ∧ z.2.2 ∈ A}

theorem correct (A : Set H) (t : ℝ) :
    a.outcome R ∈ accept A t ↔ a.post R A t := by
  by_cases he : a.enters R a.pivot (a.first R a.pivot)
  · simp [outcome,he,accept,post]
  simp [outcome,he,accept,post]

def finishSet (A : Set H) (D : ℝ) : Set ((ℝ × H) × Outcome H) :=
  {u | u.1.1 ∈ Icc 0 D ∧ u.2 ∈ accept A (D-u.1.1)}

theorem rejected {A : Set H} {n : ℕ} (h : a.enters R a.pivot n)
    (hf : ∀ i, a.pivot ≤ i → i < n → ¬ a.opens R i)
    (hv : ¬ a.tag n ∨ a.display n ∉ A) (D : ℝ) :
    a.outcome R ∉ accept A D := by
  have he := first_bounds h
  have hh : a.first R a.pivot = n :=
    le_antisymm he.2 (le_of_not_gt fun h' => hf _ he.1.1 h' he.1.2)
  rw [correct,post,hh]
  exact fun hp => hv.elim (fun h' => h' hp.2.2.1) (fun h' => h' hp.2.2.2)

variable [MeasurableSpace H]

theorem measurable_finish {A : Set H} (ha : MeasurableSet A) (D : ℝ) :
    MeasurableSet (finishSet A D) := by
  exact (measurableSet_Icc.preimage (measurable_fst.fst)).inter
    ((measurableSet_le measurable_snd.fst (measurable_const.sub measurable_fst.fst)).inter
      (((measurableSet_singleton true).preimage measurable_snd.snd.fst).inter
        (ha.preimage measurable_snd.snd.snd)))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (z : Ω → Tape I J O H) (k : Kernel H (Outcome H))

def rebuildLaw :=
  (μ.restrict {ω | (z ω).gate R}).map (fun ω => (z ω).atGate)

def follow (x : H) (t : ℝ) (A : Set H) := k x (accept A t)

/-- Strong Markov hypothesis on the full paid state stopped at rebuild.
The future law is specified without choosing A or D. -/
structure Restarts : Prop where
  joint : Measurable (fun ω => ((z ω).atGate,(z ω).outcome R))
  conditional :
    (μ.restrict {ω | (z ω).gate R}).map (fun ω => ((z ω).atGate,(z ω).outcome R)) =
       (rebuildLaw R μ z) ⊗ₘ (k.comap Prod.snd measurable_snd)

variable {C : Capacity I J} {p : Price I J O} [IsFiniteMeasure μ] [IsMarkovKernel k]
theorem first_rebuild (paid : ∀ ω, Recording C p R (z ω))
    (h : Restarts R μ z k) {A : Set H} (ha : MeasurableSet A) (D : ℝ) :
    μ {ω | (z ω).success R A D} =
      ∫⁻ y in (Icc 0 D ×ˢ univ), follow k y.2 (D-y.1) A ∂rebuildLaw R μ z := by
  have he := measurable_finish ha D
  have hp :
      {ω | (z ω).success R A D} =
        (fun ω => ((z ω).atGate,(z ω).outcome R)) ⁻¹' finishSet A D ∩ {ω | (z ω).gate R} := by
    ext ω
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,finishSet,atGate,correct,
      split R (z ω) (paid ω) A D]
    tauto
  haveI : IsFiniteMeasure (rebuildLaw R μ z) := by unfold rebuildLaw; infer_instance
  rw [hp,← Measure.restrict_apply (h.joint he),← Measure.map_apply h.joint he,
    h.conditional,Measure.compProd_apply he,
    ← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro y
  by_cases hy : y.1 ∈ Icc 0 D
  · rw [indicator_of_mem (show y ∈ (Icc 0 D ×ˢ (univ : Set H)) from ⟨hy,trivial⟩),
      Kernel.comap_apply,follow]
    congr 1
    ext v
    exact and_iff_right hy
  rw [indicator_of_notMem (show y ∉ (Icc 0 D ×ˢ (univ : Set H)) from fun hh => hy hh.1)]
  have he' : Prod.mk y ⁻¹' finishSet A D = ∅ := by ext v; exact iff_of_false (fun hv => hy hv.1) (notMem_empty v)
  rw [he',measure_empty]

end Tape
end RenewableSelfRevision.Chamber
