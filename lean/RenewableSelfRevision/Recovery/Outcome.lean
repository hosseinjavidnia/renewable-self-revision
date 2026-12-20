import RenewableSelfRevision.Recovery.Projection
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

def mandatory : Plant → Bool → ℕ
  | .catalyst, true => 1
  | _, _ => 0

/-- All flags denote paid physical outcomes. Unused operations may be
latched clear only when the corresponding physical guard is empty. -/
structure Attempt where
  sign : Bool
  flip : Bool
  signal : Option Bool
  raceWon : Bool
  switched : Bool
  lost : Bool
  failed : Bool
  moved : ℕ
  assessed : ℕ
  intact : Bool
  released : Bool
  installed : Bool
  pilot : Bool
  service : Bool
  clean : Bool
  apparatus : Bool
  work : Bool
  newRecord : Bool
  validated : Bool

def disposition (i : Plant) (x : Attempt) :=
  x.moved = mandatory i x.flip ∧ x.assessed = x.moved ∧
  x.intact ∧ x.released = x.flip ∧ x.installed = xor x.sign x.flip ∧
  (i = .catalyst → x.flip → x.pilot)

def marked (i : Plant) (x : Attempt) :=
  x.signal = some x.flip ∧ disposition i x ∧ x.service ∧
  x.clean ∧ x.apparatus ∧ x.work ∧ x.newRecord = x.flip ∧ x.validated

def clear (x : Attempt) :=
  ¬x.switched ∧ x.signal = some x.flip ∧ ¬x.lost ∧ ¬x.failed

def completed (i : Plant) (x : Attempt) :=
  clear x ∧ x.raceWon ∧ marked i x

structure Wiring (i : Plant) (x : Attempt) : Prop where
  delivered : clear x → disposition i x
  terminal : clear x → x.raceWon → x.service
  mandatory : x.service → x.raceWon ∨ x.switched

def fail (x : Attempt) : Fin 7 → Prop :=
  ![¬x.clean, x.newRecord ≠ x.flip, ¬x.validated, ¬x.apparatus, ¬x.work,
    x.lost ∨ x.failed, x.switched ∨ x.signal ≠ some x.flip]
def limit : Fin 7 → ℝ :=
  ![0.002,0.002,0.002,0.002,0.002,0.005,0.001]

theorem forced {x : Attempt} (h : Wiring i x) (hr : x.raceWon)
    (hb : ∀ j, ¬fail x j) : completed i x := by
  have hc : clear x := by
    obtain ⟨hl,ht⟩ := not_or.mp (hb 5)
    obtain ⟨hs,hg⟩ := not_or.mp (hb 6)
    exact ⟨hs,not_ne_iff.mp hg,hl,ht⟩
  exact ⟨hc,hr,hc.2.1,h.delivered hc,h.terminal hc hr,not_not.mp (hb 0),
    not_not.mp (hb 3),not_not.mp (hb 4),not_ne_iff.mp (hb 1),not_not.mp (hb 2)⟩

theorem flip {x : Attempt} (h : completed i x) (hb : x.flip) :
    x.service ∧ x.intact ∧ x.released ∧ x.installed ≠ x.sign ∧
    x.newRecord ∧ x.validated ∧ x.apparatus ∧ x.work ∧ x.clean ∧
    (i = .catalyst → x.moved = 1 ∧ x.assessed = 1 ∧ x.pilot) := by
  obtain ⟨_,_,_,⟨hm,ha,hi,hr,he,hp⟩,hs,hc,hu,hw,hv,hz⟩ := h
  refine ⟨hs,hi,hr.trans hb,?_,hv.trans hb,hz,hu,hw,hc,fun h => ?_⟩
  · rw [he,hb]; cases x.sign <;>decide
  rw [h,hb] at hm
  exact ⟨hm,ha.trans hm,hp h hb⟩

theorem stay {x : Attempt} (h : completed i x) (hb : x.flip = false) :
    x.service ∧ x.intact ∧ x.installed = x.sign ∧ x.moved = 0 ∧
    x.newRecord = false ∧ x.released = false ∧ x.apparatus ∧ x.work ∧ x.clean := by
  obtain ⟨_,_,_,⟨hm,_,hi,hr,he,_⟩,hs,hc,hu,hw,hv,_⟩ := h
  refine ⟨hs,hi,by simp [he,hb],?_,hv.trans hb,hr.trans hb,hu,hw,hc⟩
  cases i <;>simp [hm,hb,mandatory]

variable [IsProbabilityMeasure μ]

theorem demand (f : Ω → Attempt) (h : ∀ ω, Wiring i (f ω))
    (hr : μ.real {ω | (f ω).raceWon} ∈ Icc i.ideal i.compulsory)
    (hf : ∀ j, μ.real {ω | (f ω).raceWon ∧ fail (f ω) j} ≤ limit j)
    (hs : μ.real {ω | (f ω).switched} ≤ 0.001) :
    i.strong < μ.real {ω | completed i (f ω)} ∧
    μ.real {ω | completed i (f ω)} ≤ μ.real {ω | marked i (f ω)} ∧
    μ.real {ω | marked i (f ω)} ≤ μ.real {ω | (f ω).service} ∧
    μ.real {ω | (f ω).service} ≤ i.upper := by
  have hh : {ω | (f ω).raceWon} ⊆ {ω | completed i (f ω)} ∪
      ⋃ j, {ω | (f ω).raceWon ∧ fail (f ω) j} := by
    intro ω hw
    refine or_iff_not_imp_right.mpr fun hn => forced (h ω) hw (fun j hj => ?_)
    exact hn (mem_iUnion.mpr ⟨j,hw,hj⟩)
  have he : ∑ j, limit j ≤ 0.02 := by norm_num [limit,Fin.sum_univ_succ]
  exact ⟨(i.conditional _ _ _ _ hh hr.1 hf he).2,
    measureReal_mono (fun _ hw => hw.2.2),measureReal_mono (fun _ hw => hw.2.2.1),
    i.final_ceiling _ _ _ (fun ω hw => (h ω).mandatory hw) hr.2 hs⟩

end Outcome
end RenewableSelfRevision.Recovery
