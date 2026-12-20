import RenewableSelfRevision.HistoricalCore.S012_019Transfer

/-! S12.19. Every piece of a finite interval certificate must be
witnessed in one history. A unique endpoint alone does not determine
whether a separate branch intervened. -/
namespace RenewableSelfRevision.HistoricalCore.Rooted

namespace Event
open Finset
variable {R : Type*} [DecidableEq R]

/-- Each cut carries the ordered transfer prefix and the eligible role
occurrences supported throughout the corresponding certified piece. -/
def cover (cuts : List (List (Event R) × Finset R)) (C : Finset R) : Bool :=
  cuts.all (fun d => decide ((trace C d.1 ∩ d.2).Nonempty))

theorem cover_iff (cuts : List (List (Event R) × Finset R)) (C : Finset R) :
    cover cuts C = true ↔ ∀ d ∈ cuts, ∃ x ∈ d.2, Origin C d.1 x := by
  simp only [cover,List.all_eq_true,decide_eq_true_eq]
  refine forall_congr' (fun d => imp_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(mem_inter.mp hx).2,complete (mem_inter.mp hx).1⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,mem_inter.mpr ⟨sound h,hx⟩⟩

/-- Two candidate colour sets reach the same profile. A union would
incorrectly pass the whole-segment check even though neither can. -/
theorem mixture :
    let a : Finset Bool := {true}
    let b : Finset Bool := {false}
    let test := cover [([],a),([],b)]
    test a = false ∧ test b = false ∧ test (a ∪ b) = true := by decide

/-- Every step changes material occurrence. The final witness survives
despite excluding every initial occurrence. -/
theorem turnover :
    let a : Event (Fin 3) := ⟨{0},1,true⟩
    let b : Event (Fin 3) := ⟨{1},2,true⟩
    let h := cover [([],{0}),([a],{1}),([a,b],{2})]
    let t := transfer {0} [a,b] {2} h
    t = {2} ∧ (0 : Fin 3) ∉ t := by decide

end Event

namespace Record

def route (fork : Bool) : Record Bool Bool Bool where
  root := (false,{false})
  offered n x := if n = 0 then (if fork then {false,true} else {true})
    else if n = 1 ∧ x then {true} else ∅
  target _ _ a := a
  transfer _ _ a := {a}

theorem branch :
    (route false).reports 1 = {true} ∧
    (route true).reports 1 = {false,true} ∧
    (route false).reports 2 = {true} ∧
    (route true).reports 2 = {true} := by decide

/-- Even observing the complete terminal bag, no rule can recover
whether the source coexisted with a separately established branch. -/
theorem terminal :
    ¬∃ rule : Finset (Node Bool Bool) → Bool, ∀ b, rule ((route b).bag 2) = b := by
  rintro ⟨r,h⟩
  have hh : (route true).bag 2 = (route false).bag 2 := by decide
  have he := h true
  rw [hh,h false] at he
  contradiction

/-- Numerical identity may require an independently registered process
track even on a single edge with no temporal overlap. Erasing that mark
preserves the entire relay data. -/
structure Annotated (V R E : Type*) where
  history : Record V R E
  track : Bool

theorem erasure :
    ¬∃ rule : Record Bool Bool Bool → Bool,
      ∀ a : Annotated Bool Bool Bool, rule a.history = a.track := by
  rintro ⟨r,h⟩
  have hl : r (route false) = true := h ⟨_,true⟩
  have hr : r (route false) = false := h ⟨_,false⟩
  exact Bool.noConfusion (hl.symm.trans hr)

end Record
end RenewableSelfRevision.HistoricalCore.Rooted
