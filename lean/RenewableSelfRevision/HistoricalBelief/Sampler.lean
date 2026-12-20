import RenewableSelfRevision.HistoricalBelief.Physical
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Sampler
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

def draw (i : I) (x : X) := {ω : I → X | ω i=x}

def single (X : Type*) [MeasurableSpace X] (i : I) :=
  MeasurableSpace.comap (Function.eval i : (I → X) → X) inferInstance

def prior (X : Type*) [MeasurableSpace X] (R : Set I) := ⨆ i ∈ R,single X i

omit [MeasurableSingletonClass X] in
theorem le (R : Set I) : prior X R ≤ (inferInstance : MeasurableSpace (I → X)) := by
  apply iSup₂_le
  intro i _
  exact (measurable_pi_apply i).comap_le

omit [MeasurableSingletonClass X] in
theorem more {R T : Set I} (h : R ⊆ T) : prior X R ≤ prior X T := by
  apply iSup₂_le
  intro i hi
  exact le_iSup₂_of_le i (h hi) le_rfl

theorem seen {i : I} (x : X) {R : Set I} (h : i ∈ R) :
    MeasurableSet[prior X R] (draw i x) :=
  (show single X i ≤ prior X R from le_iSup₂_of_le i h le_rfl) _ ⟨{x},measurableSet_singleton _,rfl⟩

theorem fresh (m : I → Measure X) [∀ i,IsProbabilityMeasure (m i)]
    (i : I) (x : X) {E : Set (I → X)} {R : Set I} (h : i ∉ R)
    (he : MeasurableSet[prior X R] E) :
    (Measure.infinitePi m).real (E ∩ draw i x) = (Measure.infinitePi m).real E * (m i).real {x} := by
  have hh : iIndep (single X (I:=I)) (Measure.infinitePi m) :=
    iIndepFun_infinitePi (μ:=m) (X:=fun _ => id) (fun _ => measurable_id)
  have hc : Disjoint R {i} := Set.disjoint_singleton_right.mpr h
  have hd := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hh hc
  have hx := (indep_iff_forall_indepSet _).mp hd E (draw i x) he
    (seen x (mem_singleton i))
  have hm : (Measure.infinitePi m) (draw i x) = m i {x} :=
    (measurePreserving_eval_infinitePi m i).measure_preimage (measurableSet_singleton x).nullMeasurableSet
  simp only [measureReal_def,hx.measure_inter_eq_mul,hm,ENNReal.toReal_mul]

variable [Fintype X]

def law (p : X → ℝ) (hp : Predictor.Law p) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.nn x),hp.sum,ENNReal.ofReal_one])

theorem point (p : X → ℝ) (hp : Predictor.Law p) (x : X) :
    (law p hp).toMeasure.real {x} = p x := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ x (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (hp.nn x)

end RenewableSelfRevision.HistoricalBelief.Sampler
