import RenewableSelfRevision.Recovery.Commissioned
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
open Hardware.Lane
variable {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]

theorem power (calibrated outage failed : Set Ξ)
    (hu : univ ⊆ calibrated ∪ (outage ∪ failed))
    (hv : ν.real outage < 0.001) (hf : ν.real failed < 0.001/4) :
    ν.real calibrated ∈ Icc (0.998:ℝ) 1 := by
  have hh := (measureReal_mono (μ:=ν) hu).trans (measureReal_union_le ..)
  rw [measureReal_univ_eq_one] at hh
  exact ⟨by linarith [measureReal_union_le (μ:=ν) outage failed],measureReal_le_one⟩

def founder (p q : ℝ) (s : Bool) (l : ℕ) :=
  ENNReal.ofReal q • d.commissioned p s l

theorem reached (hp : p ∈ Icc (0.998:ℝ) 1) (s : Bool) {l : ℕ}
    (hl : (0.51:ℝ)^l < 0.001) {q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (q * 0.995) ≤ d.founder p q s l univ := by
  rw [founder,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hq]
  exact mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (d.loaded hp s hl).1.le).trans
    ENNReal.ofReal_toReal_le)

theorem joint (s : Bool) (c : Limits) (pattern formed : Set Ξ)
    (hc : c.Chain ν pattern twice formed)
    (hp : p ∈ Icc (0.998:ℝ) 1) {l : ℕ} (hl : (0.51:ℝ)^l < 0.001)
    (signs : List Bool) :
    let k := c.chance twice * 0.995 * (i.lower/2)^signs.length
    0 < k ∧ ENNReal.ofReal (k * ν.real pattern) ≤ (2⁻¹:ℝ≥0∞)^signs.length *
      Renewal.advance (signs.map (d.kernel R)) (d.founder p (ν.real formed) s l) univ :=
  conjunction (μ:=ν) (J:=Unit) i c pattern formed hc univ MeasurableSet.univ _
    (d.reached hp s hl measureReal_nonneg) (d.kernel R) (fun _ _ => d.μ)
    (fun _ _ => inferInstance) (fun b x _ => ⟨d.check R x b,(d.probability b R x).symm.le⟩)
    signs

theorem change (x : d.Cache) {w : d.Ω} (h : w ∈ (d.admission R).change x) :
    let a := outcome i (d.run x.1 (R x) true w)
    (d.update x true w).1 ≠ x.1 ∧ a.service ∧ a.released ∧ a.newRecord ∧
    a.validated ∧ a.apparatus ∧ a.work ∧ a.clean ∧
    (i = .catalyst → a.moved = 1 ∧ a.assessed = 1 ∧ a.pilot) := by
  obtain ⟨_,_,hs,ha,hw,hd,hf,_⟩ := d.transferred (d.record 1 one_pos x) (R x) true (w:=w) h
  obtain ⟨he,hr,hv,ht,hg⟩ := hf rfl
  rw [←d.inherited 1 one_pos R x true w h] at he
  exact ⟨he,hs,hr,hv,ht,ha,hw,hd,hg⟩

end Desk
end Tape
end RenewableSelfRevision.Recovery
