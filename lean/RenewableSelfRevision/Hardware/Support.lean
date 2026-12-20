import RenewableSelfRevision.Formation.Assembly
import Mathlib.Probability.Independence.Basic

open Real Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Marks (I : Type*) (μ : Measure Ω) where
  hit : I → Set Ω
  meas : ∀ i, MeasurableSet (hit i)
  indep : iIndepSet hit μ

namespace Marks

variable (M : Marks I μ)

def generated (s : Set I) := MeasurableSpace.generateFrom {t | ∃ i ∈ s, M.hit i = t}
def uses (s : Set I) (e : Set Ω) := MeasurableSet[M.generated s] e

omit [IsProbabilityMeasure μ] in
theorem basic {s : Set I} {i : I} (h : i ∈ s) : M.uses s (M.hit i) :=
  MeasurableSpace.measurableSet_generateFrom ⟨i,h,rfl⟩

omit [IsProbabilityMeasure μ] in
theorem widen {s t : Set I} {e : Set Ω} (h : M.uses s e) (ha : s ⊆ t) : M.uses t e :=
  MeasurableSpace.generateFrom_mono (by
    rintro u ⟨i,hi,rfl⟩
    exact ⟨i,ha hi,rfl⟩) e h

omit [IsProbabilityMeasure μ] in
theorem measurable {s : Set I} {e : Set Ω} (h : M.uses s e) : MeasurableSet e :=
  MeasurableSpace.generateFrom_le (by
    rintro u ⟨i,_,rfl⟩
    exact M.meas i) e h

omit [IsProbabilityMeasure μ] in
theorem pair {s t : Set I} {e f : Set Ω} (he : M.uses s e) (hf : M.uses t f)
    (hd : Disjoint s t) : μ.real (e ∩ f) = μ.real e * μ.real f := by
  have hh := (Indep_iff _ _ μ).mp
    (iIndepSet.indep_generateFrom_of_disjoint M.meas M.indep s t hd) e f he hf
  rw [measureReal_def,hh,ENNReal.toReal_mul]
  rfl

theorem family (T : Finset J) (s : J → Set I) (e : J → Set Ω)
    (he : ∀ j, M.uses (s j) (e j))
    (hd : (T : Set J).PairwiseDisjoint s) :
    μ.real (⋂ j ∈ T, e j) = ∏ j ∈ T, μ.real (e j) := by
  induction T using Finset.induction_on with
  | empty => simp [measureReal_univ_eq_one]
  | @insert j T hj ih =>
    have hp : (T : Set J).PairwiseDisjoint s := fun _ ha _ hb => hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    have h : Disjoint (s j) (⋃ k ∈ T, s k) := by
      refine disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hk => ?_
      exact hd (by simp) (by simp [hk]) (by rintro rfl; contradiction)
    have ht : M.uses (⋃ k ∈ T, s k) (⋂ k ∈ T, e k) :=
      MeasurableSet.biInter T.countable_toSet fun k hk =>
        M.widen (he k) (subset_iUnion₂_of_subset k hk Subset.rfl)
    rw [Finset.prod_insert hj,Finset.set_biInter_insert, M.pair (he j) ht h, ih hp]

theorem any (T : Finset J) (s : J → Set I) (e : J → Set Ω)
    (he : ∀ j, M.uses (s j) (e j))
    (hd : (T : Set J).PairwiseDisjoint s) :
    μ.real (⋃ j ∈ T, e j) = 1 - ∏ j ∈ T, (1-μ.real (e j)) := by
  have hc : ∀ j, M.uses (s j) (e j)ᶜ := fun j => MeasurableSet.compl (he j)
  have hh := M.family T s (fun j => (e j)ᶜ) hc hd
  have hm : MeasurableSet (⋃ j ∈ T, e j) :=
    MeasurableSet.biUnion T.countable_toSet fun j _ => M.measurable (he j)
  simp_rw [measureReal_compl (M.measurable (he _)),measureReal_univ_eq_one] at hh
  rw [← hh, ← Set.compl_iUnion₂, measureReal_compl hm, measureReal_univ_eq_one]
  ring

omit [IsProbabilityMeasure μ] in
theorem all (s : Finset I) : μ.real (⋂ i ∈ s, M.hit i) = ∏ i ∈ s, μ.real (M.hit i) := by
  rw [measureReal_def, M.indep.meas_biInter s, ENNReal.toReal_prod]
  rfl

theorem basal (T : Finset I) (p : ℝ) (hp : ∀ i ∈ T, μ.real (M.hit i) = p) :
    μ.real (⋃ i ∈ T, M.hit i) = 1 - (1-p)^T.card := by
  have h : (T : Set I).PairwiseDisjoint (fun i => ({i} : Set I)) := by
    intro i _ j _ h; simp [h]
  rw [M.any T _ M.hit (fun i => M.basic (mem_singleton i)) h]
  rw [←Finset.prod_const]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [hp i hi]

end Marks
end RenewableSelfRevision.Hardware

