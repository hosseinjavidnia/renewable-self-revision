import RenewableSelfRevision.Recovery.Launch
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
open Guard Outcome

/-- The measured successes of both branches on an enlarged clock space.
The kernel on the extra change event may also reroute a report and
change its probability of being issued. -/
theorem conditional {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (proj : Bool → Z → d.Ω) (s y w p : Bool) (hs : d.Socket)
    (L A F : Bool → Set Z) (h : d.Observation ν proj s y L)
    (hm : ∀ v, MeasurableSet (A v)) (hc : ¬agrees i y w p)
    (ha : ∀ z ∈ L y ∩ A y, proj y z ∉ d.incident y → d.endpoint y w p (proj y z))
    (hf : proj y ⁻¹' d.goal s (d.allReport s y) y ⊆ F y) :
    let V := fun U : Bool → Set Z =>
      (ν.real (L y ∩ U y)+ν.real (L (!y) ∩ U (!y)))/(ν.real (L y)+ν.real (L (!y)))
    0 < ν.real (L y)+ν.real (L (!y)) ∧ V A ≤ 1 ∧ V A+0.00022 < V F := by
  intro V
  have ha' := d.upper_score ν proj s y h A w p hm ha
  have hf' := d.lower_score ν proj s y h F hf
  have hu := d.command y s (d.allReport s y) hs (d.rivals y w p) (d.only s y)
    (by rw [only,if_pos rfl]) hc (d.extreme s y w p)
  exact ⟨(d.denominator_bounds ν proj s y h).1,ha'.trans hu.1,
    ((add_le_add_right ha' _).trans_lt hu.2).trans_le hf'⟩

/-- A calibrated and powered initialization is paid once, including
unsuccessful input draws. The relative word is fixed before sampling. -/
theorem renewal (R : d.Cache → Bool → d.Ω → Path n)
    (hp : p ∈ Icc (0.998:ℝ) 1) (s : Bool) {l : ℕ} (hl : (0.51:ℝ)^l < 0.001)
    (w : List Bool) :
    let ν := d.commissioned p s l
    0.995 < ν.real univ ∧ ν univ ≤ 1 ∧
    ENNReal.ofReal (0.995 * i.lower^w.length) ≤
      Renewal.advance (w.map (d.kernel R)) ν univ ∧
    (∀ x b, ENNReal.ofReal i.strong < d.kernel R b x univ ∧
      d.kernel R b x univ ≤ d.μ (d.delivered R x b) ∧
      d.μ (d.delivered R x b) ≤ ENNReal.ofReal i.upper) ∧
    (∀ x, ∀ z ∈ (d.admission R).change x,
      (d.update x true z).1 ≠ x.1 ∧ (outcome i (d.run x.1 (R x) true z)).validated ∧
      (outcome i (d.run x.1 (R x) true z)).apparatus ∧
      (outcome i (d.run x.1 (R x) true z)).work) := by
  intro ν
  obtain ⟨hn,hu⟩ := d.loaded hp s hl
  refine ⟨hn,hu,?_,fun x b => d.inspected b R x,fun x z h => ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow i.bounds.1.le]
    exact (mul_le_mul' ((ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_toReal_le)
      le_rfl).trans (d.prescribed R ν w)
  obtain ⟨hh,_,_,_,ha,hb,hc,_⟩ := d.change R x h
  exact ⟨hh,ha,hb,hc⟩

theorem locked (R : d.Cache → Bool → d.Ω → Path n)
    (x : d.Cache) (E : Bool → Set d.Ω) (replace : Bool → d.Ω → Bool)
    (h : ∀ b, E b ⊆ {w | d.endpoint b false (replace b w) w} ∪ d.incident b) :
    let q := fun b => d.μ.real (d.goal x.1 (R x) b)
    d.μ.real (E true)+2*0.004 < 0.995*q true ∧
    (d.μ.real (E false)+d.μ.real (E true))/2+2*0.004 < 0.995*((q false+q true)/2) := by
  intro q
  obtain ⟨hr,ha⟩ := d.old E replace h
  have hh (v : Bool) : i.strong < q v := (Hardware.Lane.row i (d.check R x v)).2
  have h₁ : wrongCap i+ε+2*0.004 < 0.995*i.strong := by
    cases i <;>norm_num [wrongCap,Plant.strong] <;>linarith [d.small.2]
  have h₂ : i.locked+2*0.004 < 0.995*i.strong := by
    cases i <;>norm_num [Plant.locked,Plant.strong]
  exact ⟨by linarith [hh true],by linarith [hh true,hh false]⟩

end Desk
end Tape
end RenewableSelfRevision.Recovery
