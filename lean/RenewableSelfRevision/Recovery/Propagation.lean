import RenewableSelfRevision.Recovery.Bank
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open ProbabilityTheory Outcome
variable (R : d.Cache → Bool → d.Ω → Path n)

def kernel (b : Bool) : Kernel d.Cache d.Cache where
  toFun s := (d.μ.restrict (d.goal s.1 (R s) b)).map (d.update s b)
  measurable' := measurable_of_countable _

theorem paths (x : d.Cache) (A : Set d.Cache) :
    d.kernel R b x A = d.μ ((d.update x b ⁻¹' A) ∩ (d.goal x.1 (R x) b)) := by
  have ha := (Set.toFinite A).measurableSet
  change Measure.map _ _ _ = _
  rw [Measure.map_apply (measurable_of_countable _) ha,Measure.restrict_apply (d.legal_event _)]

theorem probability (x : d.Cache) :
    d.kernel R b x univ = d.μ (d.check R x b).paid := by
  rw [paths,preimage_univ,univ_inter]
  rfl

theorem inspected (x : d.Cache) :
    ENNReal.ofReal i.strong < d.kernel R b x univ ∧
    d.kernel R b x univ ≤ d.μ (d.delivered R x b) ∧
    d.μ (d.delivered R x b) ≤ ENNReal.ofReal i.upper := by
  rw [probability]
  obtain ⟨hl,hu⟩ := d.service R x b
  refine ⟨?_,measure_mono hl,?_⟩
  · have hh := (Hardware.Lane.row i (d.check R x b)).2
    exact ((ENNReal.ofReal_lt_ofReal_iff
      ((i.bounds.1.trans i.bounds.2.1).trans hh)).mpr hh).trans_le ENNReal.ofReal_toReal_le
  exact (ENNReal.ofReal_toReal (measure_ne_top d.μ (d.delivered R x b))).symm.trans_le
    (ENNReal.ofReal_le_ofReal hu)

theorem prescribed (ν : Measure d.Cache) (w : List Bool) :
    ν univ * (ENNReal.ofReal i.lower)^w.length ≤
      Renewal.advance (w.map (d.kernel R)) ν univ := by
  apply i.prescribed _ MeasurableSet.univ
  intro b x _
  exact (ENNReal.ofReal_le_ofReal (i.bounds.2.1.le)).trans (d.inspected b R x).1.le

theorem crossover (ν μ : Measure d.Cache) (J : Bool → Kernel d.Cache d.Cache)
    {A p M P : ℝ} (hp : 0 < p) (hc : M < P)
    (ha : ENNReal.ofReal p ≤ ν univ) (hb : μ univ ≤ 1)
    (hj : ∀ b x, J b x univ ≤ ENNReal.ofReal (Hardware.Trial.ceiling i))
    (signs : List Bool)
    (ht : max (A/(P-M)) (log (1/p)/log (i.lower/Hardware.Trial.ceiling i)) < (signs.length:ℝ)) :
    A+signs.length*M < signs.length*P ∧
    Renewal.advance (signs.map J) μ univ < Renewal.advance (signs.map (d.kernel R)) ν univ :=
  Hardware.Trial.full i univ MeasurableSet.univ ν μ (d.kernel R) J hp hc ha hb
    (fun b x _ => (ENNReal.ofReal_le_ofReal (i.bounds.2.1.le)).trans (d.inspected b R x).1.le)
    hj signs ht

end Desk
end Tape
end RenewableSelfRevision.Recovery
