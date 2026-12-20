import RenewableSelfRevision.Inspection.History

/-! A one-release journal with paid measured records. The law samples
the row, while the updater only reads actual fields. No fresh hidden
input is an argument to the updater. This journal takes the sampled
readings on every branch. A physical instrument with different readings
after a shock requires its own Link.Journal, not this implementation. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


abbrev Readings (m : ℕ) :=
  (Fin m → Pairing) × (Fin m → Bool) × (Fin m → Gauge.Test)

def commitData (x : d.Cache) (released : Bool) (v : Readings n) :=
  if released then
    if hv : references d.offset v then (!x.1,⟨v,hv⟩) else x
  else x

def reading (w : d.Ω) : Readings n := (d.train b w,d.evidence b w,d.slopes b w)

theorem measured_update (w : d.Ω) (x : d.Cache) (R : Bool → d.Ω → Path n)
    (h : w ∈ d.strict b) :
    let a := outcome i (d.run x.1 R b w)
    d.update x b w = d.commitData x a.released (d.reading b w) ∧
    (a.released → references d.offset (d.reading b w) ∧ (∀ j, d.receipt b j w)) := by
  have ht := d.strict_paid b x.1 R h
  have ha := ht.2.2.2.1.2.2.2.1
  have hv : (outcome i (d.run x.1 R b w)).flip = b := by
    rw [run,d.intact _ _ _ h.2];rfl
  dsimp only
  rw [ha,hv]
  cases b
  · simp [commitData,update]
  have hw := d.fresh_rank (d.record 1 one_pos x) R ht
  have hr : references d.offset (d.reading true w) :=
    ⟨hw.1,hw.2.1,hw.2.2.1⟩
  refine ⟨?_,fun _ => ⟨hr,hw.2.2.2⟩⟩
  simp only [commitData,update,if_true,dif_pos hr,dif_pos hw]
  rfl

/-- This ready test is independent of the hidden truth and of whether a
return is tagged. Invalid issued records leave a live obstruction. -/
def closed (a : Attempt) := a.service ∧ a.clean ∧ a.apparatus ∧ a.work ∧ a.validated

def journal (R : d.Cache → Bool → d.Ω → Path n) (x : d.Cache) (D : ℝ) :
    Link.Journal d.Ω d.Cache where
  ready w k :=
    let a := outcome i (d.run x.1 (R x) b w)
    k = 1 ∧ closed a ∧ (a.released → references d.offset (d.reading b w))
  active w _ := point i (d.run x.1 (R x) b w)
  cost _ _ := D
  endAt w _ := d.commitData x (outcome i (d.run x.1 (R x) b w)).released (d.reading b w)
  tagged w _ := marked i (outcome i (d.run x.1 (R x) b w))

theorem released (R : d.Cache → Bool → d.Ω → Path n) (x : d.Cache) (D : ℝ) :
    (d.standard b).Records (d.run x.1 (R x) b) univ x.1 (d.journal b R x D) D := by
  refine ⟨d.standard_traced b x.1 (R x),?_,?_⟩
  · intro w hn hw
    have hu : w ∈ d.strict b := by
      have hv : w ∈ (d.standard b).ticket :=
        ⟨hn, ((d.standard_traced b x.1 (R x)).service_iff hn).mp hw.2.2.2.2.1⟩
      rwa [d.standard_ticket] at hv
    have he := (d.measured_update b w x (R x) hu).2
    obtain ⟨_,_,hl,ha,hr,hc,hk,hf,hv,ht⟩ := hw
    refine ⟨1,fun j hj h => hj.ne h.1,⟨rfl,⟨hr,hc,hk,hf,ht⟩,fun h => (he h).1⟩,hr,le_rfl,?_,trivial⟩
    exact ⟨hl,ha,hr,hc,hk,hf,hv,ht⟩
  rintro w ⟨_,_,_,ha,_⟩
  exact ha

def firstKernel (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ) (b : Bool) :
    Kernel d.Cache d.Cache where
  toFun x := (d.μ.restrict (Link.returned (d.journal b R x D) D univ)).map
    (fun w => (d.journal b R x D).endAt w 1)
  measurable' := measurable_of_countable _

theorem first_law (R : d.Cache → Bool → d.Ω → Path n) (x : d.Cache) (D : ℝ) (A : Set d.Cache) :
    d.firstKernel R D b x A = d.μ (Link.returned (d.journal b R x D) D A) := by
  change Measure.map _ _ _ = _
  rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite A).measurableSet,
    Measure.restrict_apply (d.legal_event _)]
  congr 1
  ext w
  constructor
  · rintro ⟨he,k,hf,hr,ha,ht,hm,_⟩
    exact ⟨k,hf,hr,ha,ht,hm,he⟩
  rintro ⟨k,hf,hr,ha,ht,hm,he⟩
  exact ⟨he,k,hf,hr,ha,ht,hm,trivial⟩

theorem first_sub (R : d.Cache → Bool → d.Ω → Path n) (x : d.Cache) (D : ℝ) (A : Set d.Cache) :
    d.tightKernel b x A ≤ d.firstKernel R D b x A := by
  rw [tight_paths,first_law]
  apply measure_mono
  rintro w ⟨he,hw⟩
  obtain ⟨k,hf,hr,ha,ht,hm,_⟩ :=
    (d.released b R x D).eligible (show w ∈ (d.standard b).ticket from (d.standard_ticket b).symm ▸ hw)
  refine ⟨k,hf,hr,ha,ht,hm,?_⟩
  change d.update x b w ∈ A at he
  rw [(d.measured_update b w x (R x) hw).1] at he
  exact he

theorem first_word (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ)
    (ν : Measure d.Cache) (w : List Bool) :
    ν univ * (ENNReal.ofReal i.strong)^w.length ≤
      Renewal.advance (w.map (d.firstKernel R D)) ν univ :=
  history_return univ MeasurableSet.univ ν (d.firstKernel R D)
    (fun v _ => d.standard v) (fun v x => d.run x.1 (R x) v) Prod.fst
    (fun v x => d.journal v R x D) D (fun v x _ => d.released v R x D)
    (fun v x _ => d.first_law v R x D univ) w

end RenewableSelfRevision.Recovery.Tape.Desk

