import RenewableSelfRevision.Recovery.Sleeve
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Outcome
variable [IsProbabilityMeasure μ]

def correct (i : Plant) (p : Path n) :=
  p.signal = some p.flip ∧ p.held ∧ ¬p.switched ∧
  (p.flip → p.write ∧ (i = .catalyst → p.displacement))

def restore (p : Path n) :=
  p.dispose ∧ p.regenerate ∧ p.refuel ∧
    (p.flip → p.fitted ∧ (∀ j, p.receipt j) ∧ p.validate)

omit [IsProbabilityMeasure μ] in
theorem sound (p : Path n) (h : correct i p) (hr : p.raceWon) (hm : restore p) :
    completed i (outcome i p) := by
  obtain ⟨hd,hg,hw,hv⟩ := hm
  obtain ⟨hs,he,hj,hf⟩ := h
  have hc : clear (outcome i p) := by
    refine ⟨hj,hs,by simp [outcome,he],?_⟩
    cases hb : p.flip
    · simp [outcome,issued,hs,hb]
    obtain ⟨ha,ht⟩ := hf hb
    cases i <;>simp [outcome,issued,hs,hb,ha] at ht ⊢
    exact ht
  have ha := (passes hc).2.2.2.1
  have hn : fitted i p = p.flip := by
    rw [fitted,ha]
    cases hb : p.flip
    · rfl
    obtain ⟨h₁,h₂,h₃⟩ := hv hb
    simp [h₁,h₃,assess,h₂]
  exact ⟨hc,hr,hs,(wiring _ _).delivered hc,(wiring _ _).terminal hc hr,hd,hg,hw,hn,
    by simp [outcome,ha,hn]⟩

def trouble (i : Plant) (p : Path n) : Fin 7 → Prop :=
  ![¬p.dispose, (p.flip ∧ ¬p.fitted), (p.flip ∧ (¬p.validate ∨ ¬∀ j, p.receipt j)),
    ¬p.regenerate, ¬p.refuel, (¬p.held ∨ (p.flip ∧ (¬p.write ∨ (i = .catalyst ∧ ¬p.displacement)))),
    p.switched ∨ p.signal ≠ some p.flip]

omit [IsProbabilityMeasure μ] in
theorem capture (p : Path n) (hr : p.raceWon) (hf : ∀ j, ¬trouble i p j) :
    completed i (outcome i p) := by
  obtain ⟨hs,hn⟩ := not_or.mp (hf 6)
  obtain ⟨ha,hb⟩ := not_or.mp (hf 5)
  refine sound _ ⟨not_ne_iff.mp hn,not_not.mp ha,hs,fun h => ?_⟩ hr
    ⟨not_not.mp (hf 0),not_not.mp (hf 3),not_not.mp (hf 4),fun h => ?_⟩
  · exact ⟨not_not.mp fun hw => hb ⟨h,Or.inl hw⟩,fun e =>
      not_not.mp fun hg => hb ⟨h,Or.inr ⟨e,hg⟩⟩⟩
  have hu : ¬(¬p.validate ∨ ¬∀ j, p.receipt j) := fun he => hf 2 ⟨h,he⟩
  exact ⟨not_not.mp fun hh => hf 1 ⟨h,hh⟩,not_not.mp (not_or.mp hu).2,
    not_not.mp (not_or.mp hu).1⟩

def verified (i : Plant) (p : Ω → Path n) := {w | completed i (outcome i (p w))}

theorem attain (p : Ω → Path n)
    (hr : μ.real {ω | (p ω).raceWon} ∈ Icc i.ideal i.compulsory)
    (hf : ∀ j, μ.real {ω | (p ω).raceWon ∧ trouble i (p ω) j} ≤ limit j)
    (hs : μ.real {ω | (p ω).switched} ≤ 0.001) :
    i.strong < μ.real (verified i p) ∧
    μ.real (verified i p) ≤ μ.real {ω | point i (p ω)} ∧
    μ.real {ω | point i (p ω)} ≤ i.upper := by
  have hh : {ω | (p ω).raceWon} ⊆ verified i p ∪
      ⋃ j, {ω | (p ω).raceWon ∧ trouble i (p ω) j} := by
    intro ω hw
    refine or_iff_not_imp_right.mpr fun hn => capture (p ω) hw (fun j hj => ?_)
    exact hn (mem_iUnion.mpr ⟨j,hw,hj⟩)
  have he : ∑ j, limit j ≤ 0.02 := by norm_num [limit,Fin.sum_univ_succ]
  refine ⟨(i.conditional _ _ _ _ hh hr.1 hf he).2,
    measureReal_mono (fun _ hw => hw.2.2.2.2.1),?_⟩
  exact i.final_ceiling _ _ _ (fun ω hw => (wiring i (p ω)).mandatory hw) hr.2 hs

end Outcome
end RenewableSelfRevision.Recovery
