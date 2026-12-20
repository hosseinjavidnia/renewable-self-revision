import RenewableSelfRevision.Inspection.Reports

/-! Conditional comparison on complete and interrupted histories. The
silent-line alternative is a requested pulse, including automatic
retention of an incumbent when the socket has no productive contact. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)

variable {Z : Type*} [MeasurableSpace Z] {d}
namespace Lines
variable (L : ∀ b, d.Link b Z) (Y : Bool → Set Z) (y : Bool) (o : ℝ)

def Requested (turn pulse : Bool) (A : Bool → Set Z) :=
  ∀ z ∈ Y y ∩ A y, z ∈ (L y).clean → d.endpoint y turn pulse ((L y).proj z)

namespace Report
variable {L Y y} (r : Report L Y y)
include r

theorem wrong (ho : o ∈ Icc (0:ℝ) 199) (A : Bool → Set Z) {turn pulse : Bool}
    (h : Requested L Y y turn pulse A) (he : turn ≠ y) :
    given L Y y o A < Hardware.Decision.maxOther i := by
  have hc := r.ceiling o ho.1 A (d.off y) (fun z hz hs =>
    ⟨(h z hz hs).1,(h z hz hs).2.1.resolve_left he⟩)
  have he' := d.detent y
  have hu := mul_le_mul_of_nonneg_right ho.2 d.small.1.le
  cases i <;>norm_num [Hardware.Decision.maxOther,wrongCap] at he' ⊢ <;>linarith [d.small.2]

omit r in
theorem pulse {L : ∀ b, d.Link b Z} {Y : Bool → Set Z} (r : Report L Y false)
    (hi : i = .catalyst) (hs : d.Socket) (ho : o ∈ Icc (0:ℝ) 1)
    (A F : Bool → Set Z) (hf : (L false).ticket ⊆ F false) (turn : Bool)
    (h : Requested L Y false turn true A) :
    given L Y false o A + 0.00026 < given L Y false o F ∧
    given L Y false o A + 0.00004 < given L Y false o F - 0.00004 := by
  have hh : ∀ z ∈ Y false ∩ A false, z ∈ (L false).clean → (L false).proj z ∈ d.fallback := by
    intro z hz hn
    obtain ⟨hb,_,ha⟩ := h z hz hn
    by_cases hw : (L false).proj z ∈ d.filled false
    · have he := (d.clean false ((L false).no_incident hn)).1
      change d.spare false ((L false).proj z) = true at hw
      exact Or.inr ⟨hw,(ha hi).resolve_left (by simp [override,hi,hw,he])⟩
    exact Or.inl ⟨hb,hw⟩
  have hc := r.ceiling o ho.1 A d.fallback hh
  have hu := mul_le_mul_of_nonneg_right ho.2 d.small.1.le
  have ht := d.weighted (hs.productive hi) (hs.cold hi)
  have hl := r.floor o ho.1 F hf
  constructor <;>linarith [d.small.2]

omit r in
theorem fixed_tip {L : ∀ b, d.Link b Z} {Y : Bool → Set Z} (r : Report L Y true)
    (hi : i = .catalyst) (hs : d.Socket) (ho : o ∈ Icc (0:ℝ) 199)
    (A : Bool → Set Z) (turn : Bool) (h : Requested L Y true turn false A) :
    given L Y true o A < 0.01 := by
  have hc := r.ceiling o ho.1 A (d.low true) (fun z hz hn =>
    ((h z hz hn).2.2 hi).resolve_left (by simp [override,hi]))
  rw [(d.independent true).2.2.1] at hc
  linarith [hs.cold hi,mul_le_mul_of_nonneg_right ho.2 d.small.1.le,d.small.2]

theorem decision (hs : d.Socket) (ho : o ∈ Icc (0:ℝ) 199) (hl : y = false → o ≤ 1)
    (A F : Bool → Set Z) (hf : (L y).ticket ⊆ F y)
    (turn use : Bool) (hr : ¬agrees i y turn use)
    (h : Requested L Y y turn use A) :
    0 < denom L Y y o ∧ given L Y y o A ≤ 1 ∧
      given L Y y o A + 0.00022 < given L Y y o F := by
  refine ⟨(r.bounds o ho.1).1,(r.range o ho.1 A).2,?_⟩
  have ha := r.live o ho F hf
  by_cases hn : turn = y
  · have hh : i = .catalyst ∧ use ≠ y := by
      by_cases hi : i = .catalyst
      · exact ⟨hi,fun hh => hr ⟨hn,fun _ => hh⟩⟩
      exact False.elim (hr ⟨hn,fun h => False.elim (hi h)⟩)
    cases y
    · have hu : use = true := Bool.eq_true_of_not_eq_false hh.2
      rw [hu] at h
      linarith [(r.pulse o hh.1 hs ⟨ho.1,hl rfl⟩ A F hf turn h).1]
    have hu : use = false := Bool.eq_false_of_not_eq_true hh.2
    rw [hu] at h
    have hm := r.fixed_tip o hh.1 hs ho A turn h
    cases i <;>norm_num at ha <;>linarith
  have he := r.wrong o ho A h hn
  cases i <;>norm_num [Hardware.Decision.maxOther] at he ha <;>linarith

end Report

end Lines

end RenewableSelfRevision.Recovery.Tape.Desk

