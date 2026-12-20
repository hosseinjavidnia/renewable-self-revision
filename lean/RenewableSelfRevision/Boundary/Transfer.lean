import RenewableSelfRevision.Boundary.Protected

/-! No per-drive lower bound on match or on the success of matching
deployments is needed for the pooled calculation. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Events
variable (E : Events Ω) (μ : Measure Ω) [IsFiniteMeasure μ]

def good := (E.live ∩ E.correct) ∩ E.service

theorem intersection :
    μ.real E.good - μ.real (E.live \ E.opposite) ≤ μ.real E.turn := by
  have hh := measureReal_inter_add_diff (μ:=μ) (s:=E.good) E.mo
  have hu : μ.real (E.good \ E.opposite) ≤ μ.real (E.live \ E.opposite) :=
    measureReal_mono (fun _ hw => ⟨hw.1.1.1,hw.2⟩)
  change _ ≤ μ.real (E.good ∩ E.opposite)
  linarith

theorem separate {a q r : ℝ} (ha : μ.real E.live * a ≤ μ.real E.good)
    (hq : μ.real E.live * q ≤ μ.real (E.live ∩ E.opposite)) (hr : r ≤ μ.real E.live) :
    r * max 0 (a+q-1) ≤ μ.real E.turn := by
  refine (mul_le_mul_of_nonneg_right hr (le_max_left _ _)).trans ?_
  rcases le_total (a+q-1) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    exact measureReal_nonneg
  rw [max_eq_right h]
  linarith [E.intersection μ,measureReal_inter_add_diff (μ:=μ) (s:=E.live) E.mo]

theorem pooled {ν : Bool → Measure Ω} [∀ e, IsFiniteMeasure (ν e)]
    {p h : ℝ} (hn : 0 ≤ h)
    (ha : fair ν E.live * p ≤ fair ν (E.live ∩ E.correct))
    (hs : fair ν (E.live ∩ E.correct) * h ≤ fair ν E.good) :
    max 0 (p*h*fair ν E.live - fair ν (E.live \ E.opposite)) ≤ fair ν E.turn := by
  apply max_le
  · exact div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by norm_num)
  have he := (mul_le_mul_of_nonneg_right ha hn).trans hs
  unfold fair at he ⊢
  linarith [E.intersection (ν true),E.intersection (ν false)]

variable {err shift : Set Ω} {ε ξ : ℝ}

theorem deployment_mass
    (hin : E.live \ E.correct ⊆ err ∪ shift)
    (he : μ.real err ≤ ε) (hx : μ.real shift ≤ ξ) :
    max 0 (μ.real E.live - ε - ξ) ≤ μ.real (E.live ∩ E.correct) := by
  have hu := ((measureReal_mono hin).trans (measureReal_union_le err shift)).trans (add_le_add he hx)
  exact max_le measureReal_nonneg
    (by linarith [measureReal_inter_add_diff (μ:=μ) (s:=E.live) E.ma])

theorem deployment (hin : E.live \ E.correct ⊆ err ∪ shift)
    (he : μ.real (E.live ∩ err) ≤ μ.real E.live * ε)
    (hx : μ.real (E.live ∩ shift) ≤ μ.real E.live * ξ) :
    μ.real E.live * max 0 (1-ε-ξ) ≤ μ.real (E.live ∩ E.correct) := by
  have hs : E.live \ E.correct ⊆ (E.live ∩ err) ∪ (E.live ∩ shift) := by
    intro w hw
    exact (hin hw).imp (fun h => ⟨hw.1,h⟩) (fun h => ⟨hw.1,h⟩)
  have hh := E.deployment_mass μ hs he hx
  rwa [mul_max_of_nonneg _ _ measureReal_nonneg,mul_zero,mul_sub,mul_sub,mul_one]

end Events

namespace Experiment
variable {A O M : Type*} [Fintype O]
    (P : Experiment A O Ω) (ν : Bool → Measure Ω) [∀ e, IsProbabilityMeasure (ν e)]
    (n : ℕ) (E : Events Ω) (C : Table A O M)

def outcome (e : Bool) := P.stopped (C.compile n) [] (ν e)
instance (e : Bool) : IsProbabilityMeasure (P.outcome ν n C e) :=
  ⟨by rw [outcome,total_mass,measure_univ]⟩

def reliabilityPair (D : Menu (Table A O M)) :=
  D.best fun B => fair (P.outcome ν n B) E.service

/-- One table for both drives, including every abort receipt. A design
may not maximize separately on signs hidden from the program. -/
theorem funded {F : Floors} {b : Bool → ℝ} {β : ℝ} {D : Menu (Table A O M)} (hc : C ∈ D.allowed)
    (ht : ∀ e, Trial F E (P.outcome ν n C e) (b e)) (hb : β ≤ (b true+b false)/2) :
    F.floor β ≤ fair (P.outcome ν n C) E.service ∧
    fair (P.outcome ν n C) E.service ≤ P.reliabilityPair ν n E D :=
  ⟨Events.sufficient ht hb,D.available (fun B => fair (P.outcome ν n B) E.service) hc⟩

theorem separates {F : Floors} {b : Bool → ℝ} {β U : ℝ} {D N : Menu (Table A O M)}
    (hc : C ∈ D.allowed) (ht : ∀ e, Trial F E (P.outcome ν n C e) (b e))
    (hb : β ≤ (b true+b false)/2)
    (hN : ∀ t ∈ N.allowed, fair (P.outcome ν n t) E.service ≤ U)
    (hs : U < F.floor β) :
    P.reliabilityPair ν n E N < P.reliabilityPair ν n E D := by
  have hv := P.funded ν n E C hc ht hb
  exact lt_of_le_of_lt (N.upper hN) (hs.trans_le (hv.1.trans hv.2))

end Experiment
end RenewableSelfRevision.Boundary
