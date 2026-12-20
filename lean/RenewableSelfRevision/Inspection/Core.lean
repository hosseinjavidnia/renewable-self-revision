import RenewableSelfRevision.Recovery.Theorem

/-! A stricter paid path restriction. It excludes every failed clock or
measurement guard, even when a failed diagnostic on a stay could have
been followed by a successful direct action. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)

def strict := d.matchRace b \ d.incident b

theorem strict_lower : d.top - ε ≤ d.μ.real (d.strict b) := by
  have hh : d.matchRace b ⊆ d.strict b ∪ d.incident b :=
    fun w hw => or_iff_not_imp_right.mpr (fun hn => ⟨hw,hn⟩)
  have he := (measureReal_mono (μ:=d.μ) hh).trans (measureReal_union_le ..)
  rw [(d.independent b).1] at he
  linarith [d.margin b]

theorem strict_paid (s : Bool) (R : Bool → d.Ω → Path n) :
    d.strict b ⊆ d.goal s R b := by
  intro w h
  have hl : (d.run s R b w).raceWon := by
    rw [run,d.intact _ _ _ h.2]
    exact h.1
  exact capture _ hl (d.stable b s _ h.2).2

theorem strict_witness (s : Bool) (w : d.Ω) (h : w ∈ d.strict b) :
    let a := d.nominal b s w
    (∀ g, d.ok b g w) ∧ (∀ j, a.receipt j) ∧
    strobe i (d.frame b w) = some b ∧ (i = .catalyst → b → d.spare b w) ∧
    a.signal = some b ∧ a.raceWon ∧ correct i a ∧ Outcome.restore a ∧
    completed i (outcome i a) := by
  intro a
  obtain ⟨hg,hs,hg',hp,hv,hr⟩ := d.clean b h.2
  have hx : i = .catalyst → b → d.spare b w := by
    intro hi hb
    rw [hb] at hs ⊢
    exact ((certificate _ _).1.mp hs).2.2.2 hi
  have hc : correct i a := by simp [a,nominal,correct,hg,hs]
  have hu : Outcome.restore a := by simp [a,nominal,Outcome.restore,hg,hg',hp,hv,hr]
  exact ⟨hg,hr,hs,hx,hs,h.1,hc,hu,sound a hc h.1 hu⟩

def tightCheck : Hardware.Lane.Row i d.μ Unit where
  ideal := d.matchRace b
  paid := d.strict b
  lost := fun _ => d.incident b
  share := fun _ => ε
  start := (d.supported b).1
  retain := fun _ hw => or_iff_not_imp_right.mpr (fun hn =>
    ⟨hw,fun he => hn (mem_iUnion.mpr ⟨(),he⟩)⟩)
  cost := fun _ => d.margin b
  total := by simp;linarith [d.small.2]

theorem strict_bounds :
    i.strong < d.μ.real (d.strict b) ∧ d.μ.real (d.strict b) ≤ i.upper := by
  let R : d.Cache → Bool → d.Ω → Path n := fun s v => d.nominal v s.1
  obtain ⟨w,hw,_⟩ := d.exists_login false
  let x := d.login false hw
  exact ⟨(Hardware.Lane.row i (d.tightCheck b)).2,
    (measureReal_mono ((d.strict_paid b x.1 (R x)).trans (d.service R x b).1)).trans
      (d.service R x b).2⟩

end RenewableSelfRevision.Recovery.Tape.Desk

