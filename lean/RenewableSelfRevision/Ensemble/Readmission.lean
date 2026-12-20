import RenewableSelfRevision.Ensemble.High
import RenewableSelfRevision.Hardware.Commission

open Real Set MeasureTheory Matrix Finset
open RenewableSelfRevision.Supply RenewableSelfRevision.Formation RenewableSelfRevision.Hardware
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

/-- All flags, orientation and legal continuation data after the strobe
live in S. The marked event includes actual transfer and serviced
readmission. The independent stock receipt is applied outside this row. -/
structure Readmission (S Ω : Type*) [Fintype S] [MeasurableSpace Ω] (l D : ℝ) where
  law : S → Bool → Measure Ω
  prob : ∀ i e, IsProbabilityMeasure (law i e)
  restore : S → Bool → Set Ω
  change : S → Set Ω
  endAt : S → Bool → S → Set Ω
  unique : ∀ i e, Pairwise (Function.onFun Disjoint (endAt i e))
  covers : ∀ i e, restore i e ⊆ ⋃ j, endAt i e j
  marked : ∀ i, change i ⊆ restore i true
  measured : ∀ i e j, MeasurableSet (endAt i e j)
  measuredR : ∀ i e, MeasurableSet (restore i e)
  measuredJ : ∀ i, MeasurableSet (change i)
  lower : ∀ i e, l ≤ (law i e).real (restore i e)
  upper : ∀ i e, (law i e).real (restore i e) ≤ D
  turn : ∀ i, l ≤ (law i true).real (change i)

namespace Readmission
attribute [instance] prob
variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {l D : ℝ}
  (R : Readmission S Ω l D)

def fibre (i : S) (e : Bool) (A : Set Ω) (j : S) :=
  (R.law i e).real (A ∩ R.endAt i e j)

theorem disintegrate (i : S) (e : Bool) {A : Set Ω} (ha : A ⊆ R.restore i e)
    (hm : MeasurableSet A) :
    ∑ j, R.fibre i e A j = (R.law i e).real A := by
  have hd : Pairwise (Function.onFun Disjoint (fun j => A ∩ R.endAt i e j)) :=
    fun _ _ h => (R.unique i e h).mono inter_subset_right inter_subset_right
  unfold fibre
  rw [←measureReal_iUnion_fintype hd (fun j => hm.inter (R.measured i e j)),←inter_iUnion,
    inter_eq_left.mpr (ha.trans (R.covers i e))]

def K : Matrix S S ℝ :=
  of fun i j => (R.fibre i false (R.restore i false) j+R.fibre i true (R.restore i true) j)/2
def J : Matrix S S ℝ :=
  of fun i j => R.fibre i true (R.change i) j/2

theorem service (i : S) : l ≤ (R.K *ᵥ 1) i ∧ (R.K *ᵥ 1) i ≤ D := by
  simp only [K,mulVec,dotProduct,Pi.one_apply,mul_one,of_apply,←sum_div,sum_add_distrib,
    R.disintegrate i _ Subset.rfl (R.measuredR i _)]
  constructor <;> linarith [R.lower i false,R.lower i true,R.upper i false,R.upper i true]

theorem paid (i : S) : l/2 ≤ (R.J *ᵥ 1) i := by
  simp only [J,mulVec,dotProduct,Pi.one_apply,mul_one,of_apply,←sum_div,
    R.disintegrate i true (R.marked i) (R.measuredJ i)]
  exact div_le_div_of_nonneg_right (R.turn i) (by norm_num)

def machine {u q b : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hl : b < l) (hD : D < 1) (ν : S → ℝ) (hν : 0 ≤ ν) (hs : ∃ i, 0 < ν i) :
    Machine S b u q l D where
  K := R.K
  J := R.J
  ν := ν
  start := hs
  init := hν
  nn _ _ := div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by norm_num)
  marked _ _ := div_nonneg measureReal_nonneg (by norm_num)
  sub i j := sub_nonneg.mpr (div_le_div_of_nonneg_right
    (le_add_of_nonneg_of_le measureReal_nonneg
      (measureReal_mono (inter_subset_inter_left _ (R.marked i)))) (by norm_num))
  row := R.service
  turns := R.paid
  hb := hb
  hu := hu
  hq := hq
  hl := hl
  hD := hD

/-- A direct way to meet the lower premises in both classes on one
experiment. The upper input is the fresh compulsory race. -/
theorem certified {i : Plant} {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Type*} [Fintype I]
    (T : Lane.Row i μ I) (A W V : Set Ω) (ha : T.paid ⊆ A)
    (h : A ⊆ W ∪ V) (hw : μ.real W ≤ i.compulsory) (hv : μ.real V ≤ 0.001) :
    i.lower ≤ μ.real A ∧ μ.real A ≤ i.upper ∧ i.strong ≤ μ.real A :=
  ⟨(Lane.row i T).1.le.trans (measureReal_mono ha),i.final_ceiling _ _ _ h hw hv,
    (Lane.row i T).2.le.trans (measureReal_mono ha)⟩
end Readmission
end RenewableSelfRevision.Ensemble
