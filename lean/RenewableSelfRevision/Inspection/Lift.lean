import RenewableSelfRevision.Inspection.Ready

/-! A projection of a larger experiment. Other than on the stated
exception, the registered clocks resolve the individual guard fields.
The exceptional law, including silent fallback, is arbitrary. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)

variable {Z : Type*} [MeasurableSpace Z]

structure Link (Z : Type*) [MeasurableSpace Z] where
  ν : Measure Z
  prob : IsProbabilityMeasure ν
  proj : Z → d.Ω
  measured : Measurable proj
  marginal : ∀ A, ν.real (proj ⁻¹' A) = d.μ.real A
  omission : Set Z
  visible : MeasurableSet omission
  expense : ν.real omission ≤ ε
  /-- Index of this conditional row in the physical input law. -/
  index : Bool
  fixed : index = b

namespace Link
attribute [instance] prob
variable {d b} (L : d.Link b Z)

def bad := L.omission ∪ (L.proj ⁻¹' d.incident b)
def clean := L.badᶜ
def ticket := L.clean ∩ L.proj ⁻¹' d.matchRace b

theorem bad_measurable : MeasurableSet L.bad :=
  L.visible.union (L.measured (d.legal_event _))

theorem ticket_measurable : MeasurableSet L.ticket :=
  L.bad_measurable.compl.inter (L.measured (d.legal_event _))

theorem expense_bound : L.ν.real L.bad ≤ 2*ε := by
  unfold bad
  refine (measureReal_union_le ..).trans ?_
  rw [L.marginal]
  linarith [L.expense,d.margin b]

theorem clean_mass : 1-2*ε ≤ L.ν.real L.clean := by
  rw [clean,measureReal_compl L.bad_measurable,measureReal_univ_eq_one]
  linarith [L.expense_bound]

theorem ticket_lower : d.top-2*ε ≤ L.ν.real L.ticket := by
  have hh : L.proj ⁻¹' d.matchRace b ⊆ L.ticket ∪ L.bad :=
    fun z hz => or_iff_not_imp_right.mpr (fun hn => ⟨hn,hz⟩)
  have he := (measureReal_mono (μ:=L.ν) hh).trans (measureReal_union_le ..)
  rw [L.marginal,(d.independent b).1] at he
  linarith [L.expense_bound]

theorem ticket_strong : i.strong < L.ν.real L.ticket := by
  refine lt_of_lt_of_le ?_ L.ticket_lower
  have he : i.ideal ≤ d.top := (terminal_ok d.final_ok).1.1
  cases i <;>norm_num [Plant.strong,Plant.ideal,lottery.1] at * <;>
    linarith [paired.1,d.small.2]

theorem outside (E : Set Z) (A : Set d.Ω)
    (h : ∀ z ∈ E, z ∈ L.clean → L.proj z ∈ A) :
    L.ν.real E ≤ d.μ.real A + 2*ε := by
  have hh : E ⊆ (L.proj ⁻¹' A) ∪ L.bad :=
    fun z hz => or_iff_not_imp_right.mpr (h z hz)
  have he := (measureReal_mono (μ:=L.ν) hh).trans (measureReal_union_le ..)
  rw [L.marginal] at he
  linarith [L.expense_bound]

theorem limiting (E : Set Z)
    (h : ∀ z ∈ E, z ∈ L.clean → d.best b (L.proj z)) :
    L.ν.real E ≤ i.upper := by
  refine (L.outside E (d.matchRace b) h).trans ?_
  refine (add_le_add_right (d.supported b).2 _).trans ?_
  cases i <;>norm_num [Plant.compulsory,Plant.upper,lottery.1] <;>linarith [d.small.2,paired.2.1]

theorem no_incident {z : Z} (hz : z ∈ L.clean) : L.proj z ∉ d.incident b :=
  fun hc => hz (Or.inr hc)

theorem projection {z : Z} (hz : z ∈ L.ticket) : L.proj z ∈ d.strict b :=
  ⟨hz.2,L.no_incident hz.1⟩

/-- Only accessed coordinates have to agree. On death after the
challenge, no unused readmission outcome is required. -/
structure Traced (s : Bool) (x : Z → Path n) : Prop where
  report : ∀ z ∈ L.clean, (x z).signal = strobe i (d.frame b (L.proj z))
  orientation : ∀ z ∈ L.clean, (x z).sign = s ∧ (x z).flip = b ∧ ¬(x z).switched
  support : ∀ z ∈ L.clean, (x z).held = d.ok b Guard.support (L.proj z)
  execute : ∀ z ∈ L.clean, b → (x z).write = d.ok b Guard.execute (L.proj z)
  socket : ∀ z ∈ L.clean, b → i = .catalyst →
    (x z).displacement = (d.spare b (L.proj z) && d.ok b Guard.mount (L.proj z))
  race : ∀ z ∈ L.clean, (x z).raceWon = d.best b (L.proj z)
  closure : ∀ z ∈ L.clean, point i (x z) →
    (x z).dispose = d.ok b disposal (L.proj z) ∧
    (x z).regenerate = d.ok b apparatus (L.proj z) ∧
    (x z).refuel = d.ok b reload (L.proj z)
  evidence : ∀ z ∈ L.clean, point i (x z) → b →
    (x z).fitted = (d.nominal b s (L.proj z)).fitted ∧
    (x z).validate = (d.nominal b s (L.proj z)).validate ∧
    (x z).receipt = (d.nominal b s (L.proj z)).receipt

namespace Traced
variable {L} {s : Bool} {x : Z → Path n} (T : L.Traced s x)
include T

theorem delivered {z : Z} (hz : z ∈ L.clean) : (x z).signal = some b :=
  (T.report z hz).trans (d.clean b (L.no_incident hz)).2.1

theorem order {z : Z} (hz : z ∈ L.clean) : correct i (x z) := by
  obtain ⟨_,hb,hq⟩ := T.orientation z hz
  obtain ⟨hg,hs,_⟩ := d.clean b (L.no_incident hz)
  refine ⟨by rw [hb,T.delivered hz],(T.support z hz).trans (hg _),hq,?_⟩
  intro he
  have ht := hb.symm.trans he
  refine ⟨(T.execute z hz ht).trans (hg _),fun hi => ?_⟩
  have hp : d.spare b (L.proj z) = true :=
    ((certificate _ _).1.mp (hs.trans (congrArg some ht))).2.2.2 hi
  rw [T.socket z hz ht hi,hp,hg]
  rfl

theorem clear_path {z : Z} (hz : z ∈ L.clean) : clear (outcome i (x z)) := by
  obtain ⟨hs,he,hj,hf⟩ := T.order hz
  refine ⟨hj,hs,by simp [outcome,he],?_⟩
  cases hb : (x z).flip
  · simp [outcome,issued,hs,hb]
  obtain ⟨ha,ht⟩ := hf hb
  cases i <;>simp [outcome,issued,hs,hb,ha] at ht ⊢
  exact ht

theorem service_iff {z : Z} (hz : z ∈ L.clean) :
    point i (x z) ↔ d.best b (L.proj z) := by
  rw [←T.race z hz]
  exact ⟨fun h => ((wiring i (x z)).mandatory h).resolve_right (T.order hz).2.2.1,
    (wiring i (x z)).terminal (T.clear_path hz)⟩

theorem complete {z : Z} (hz : z ∈ L.ticket) : completed i (outcome i (x z)) := by
  have h := hz.1
  have he := (T.service_iff h).mpr hz.2
  obtain ⟨ha,hb,hc⟩ := T.closure z h he
  have hg := (d.clean b (L.no_incident h)).1
  refine sound _ (T.order h) ((T.race z h).trans hz.2)
    ⟨ha.trans (hg _),hb.trans (hg _),hc.trans (hg _),?_⟩
  intro hf
  have hu := (T.orientation z h).2.1.symm.trans hf
  obtain ⟨hv,hw,hy⟩ := T.evidence z h he hu
  rw [hv,hw,hy]
  exact (d.strict_witness b s _ (L.projection hz)).2.2.2.2.2.2.2.1.2.2.2 hu

theorem survivor : i.strong < L.ν.real {z | point i (x z)} ∧
    L.ν.real {z | point i (x z)} ≤ i.upper := by
  exact ⟨L.ticket_strong.trans_le (measureReal_mono (fun _ hz =>
    (T.service_iff hz.1).mpr hz.2)),L.limiting _ (fun _ hz hh => (T.service_iff hh).mp hz)⟩

end Traced
end Link

end RenewableSelfRevision.Recovery.Tape.Desk

