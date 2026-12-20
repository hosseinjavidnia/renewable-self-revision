import RenewableSelfRevision.Recovery.Alternative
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
open Outcome
variable (s : Bool) (R : Bool → d.Ω → Path n)


theorem unit (E : Bool → Set d.Ω) : d.score s R b E ≤ 1 :=
  (div_le_one (d.reach b s R).2.1).mpr
    (add_le_add (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_left))

theorem safe (E : Bool → Set d.Ω) (h : d.goal s R b ⊆ E b) :
    d.top-2*ε ≤ d.score s R b E := by
  have he : d.goal s R b ⊆ d.cell s R b b ∩ E b := subset_inter (d.paid b s R).2 h
  have ht := (d.paid b s R).1.trans (measureReal_mono (μ:=d.μ) he)
  have ha : d.μ.real (d.cell s R b b ∩ E b) ≤ d.score s R b E * d.denominator s R b := by
    rw [score,div_mul_cancel₀ _ (d.reach b s R).2.1.ne']
    exact le_add_of_nonneg_right measureReal_nonneg
  have hn : 0 ≤ d.score s R b E := div_nonneg
    (add_nonneg measureReal_nonneg measureReal_nonneg) (d.reach b s R).2.1.le
  linarith [mul_le_mul_of_nonneg_left (d.reach b s R).1.2 hn,
    mul_le_mul_of_nonneg_right (d.unit b s R E) d.small.1.le]

def fallback := (d.matchRace false \ d.filled false) ∪ (d.filled false ∩ d.low false)

theorem weighted (hk : 0.00035 ≤ d.socket false) (hc : d.lossRatio ≤ 0.001) :
    d.μ.real d.fallback ≤ d.top - 0.00028 := by
  have hu : 0.81 ≤ d.top := (lower i).le.trans (terminal_ok d.final_ok).1.1
  obtain ⟨hl,_,_,_,ha,hb⟩ := d.independent false
  have hh := measureReal_union_le (μ:=d.μ) (d.matchRace false \ d.filled false)
    (d.filled false ∩ d.low false)
  refine hh.trans ?_
  have he : d.μ.real (d.matchRace false \ d.filled false) +
      d.μ.real (d.filled false ∩ d.matchRace false) = d.μ.real (d.matchRace false) := by
    rw [inter_comm,measureReal_diff_add_inter (d.legal_event _)]
  rw [ha,hl] at he
  rw [hb]
  nlinarith [mul_le_mul hk (show 0.809 ≤ d.top-d.lossRatio by linarith)
    (by norm_num) (by linarith)]

theorem pulse (hi : i = .catalyst) (hk : 0.00035 ≤ d.socket false)
    (hc : d.lossRatio ≤ 0.001)
    (A E : Bool → Set d.Ω) (h : d.goal s R false ⊆ E false)
    (change : Bool) (hp : d.Allowed s R false change true A) :
    d.score s R false A + 0.00026 < d.score s R false E ∧
    d.score s R false A + 0.00004 < d.score s R false E - 0.00004 := by
  have ht : ∀ w ∈ d.cell s R false false ∩ A false, w ∉ d.incident false → w ∈ d.fallback := by
    intro w hw he
    obtain ⟨hb,_,ha⟩ := hp w hw he
    by_cases h : w ∈ d.filled false
    · have hh := (d.clean false he).1
      change d.spare false w = true at h
      exact Or.inr ⟨h,(ha hi).resolve_left (by simp [override,hi,h,hh])⟩
    exact Or.inl ⟨hb,h⟩
  have hh := (d.ceiling false s R A d.fallback ht).trans (add_le_add_right (d.weighted hk hc) _)
  have hv := mul_le_mul_of_nonneg_right (d.unit false s R A) d.small.1.le
  have hg := d.safe false s R E h
  constructor <;>linarith [d.small.2]

end Desk
end Tape
end RenewableSelfRevision.Recovery
