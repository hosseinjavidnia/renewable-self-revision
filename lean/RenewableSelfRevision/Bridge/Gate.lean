import RenewableSelfRevision.Bridge.Intervene
noncomputable section
namespace RenewableSelfRevision.Bridge
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
variable {X M : Type*} [MeasurableSpace X] {ε : ℝ}

open Matched.Press

/-- The state consists of the previous signal and the current cue. The
two alternative settings are scored for service on the next job. -/
def forecast (old cue act : Bool) : ℕ := (act == xor old cue).toNat
def best (old cue : Bool) := decide (forecast old cue false < forecast old cue true)

theorem prediction (x y : Bool) : best x y = xor x y ∧
    forecast x y (best x y) = 1 ∧ forecast x y (!(best x y)) = 0 := by
  cases x <;>cases y <;>decide

/-- Keep the physical job fixed when intervening on the stored signal.
Supply four packets to store, evaluate both options and run the gate,
including the dummy path. Supply three more to execute the selected job. -/
def powered (x : Chamber) := {x with work:=x.work+4, clock:=x.clock+4}
def action (old cue openGate : Bool) := if openGate then best old cue else cue
def enact (x : Chamber) (target cue old openGate : Bool) :=
  perform .internal ∅ (powered x) {opening target with setting := action old cue openGate}

theorem work (x : Chamber) (target cue old openGate : Bool) :
    let a := enact x target cue old openGate
    a.1.stock + (a.1.work - x.work) = x.stock + 7 ∧
    a.1.work = x.work+7 ∧ a.1.clock = x.clock+7 ∧
    a.1.blanks = x.blanks ∧ a.1.scrap = x.scrap+1 ∧
    a.2.supported = true ∧ a.2.changed = (action old cue openGate == target) := by
  simp [enact,perform,powered,active,opening];omega

/-- A genuine forecast when the full physical sequence follows
the binary rule. Interventions alter only the stored record. -/
theorem effective (x : Chamber) (old cue : Bool) :
    (enact x (xor old cue) cue old true).2.changed = true ∧
    (enact x (xor old cue) cue (!old) true).2.changed = false ∧
    enact x (xor old cue) cue old false = enact x (xor old cue) cue (!old) false := by
  rw [(work ..).2.2.2.2.2.2,(work ..).2.2.2.2.2.2]
  simp [action,(prediction _ _).1,enact]

abbrev Record := Bool × Bool × ℕ
def trace (x : Chamber) (target cue old gate : Bool) : Record :=
  let a := enact x target cue old gate
  (action old cue gate,a.2.changed,a.1.work-x.work)

def sure (z : Record) : Prob Record := ⟨Measure.dirac z,inferInstance⟩
def experiment (x : Chamber) (target cue : Bool) (h : ε ∈ Icc (0:ℝ) 1) (old : Bool) :=
  mix h (sure (trace x target cue old false)) (sure (trace x target cue old true))

def visits : Set (Bool × Bool) := {(true,false)}
theorem reflected (x : Chamber) (target cue : Bool) (h : ε ∈ Icc (0:ℝ) 1) :
    strength visits (experiment x target cue h) = some ε := by
  let P := fun u => sure (trace x target cue u true)
  let Q := sure (trace x target cue false false)
  have he : experiment x target cue h = fun u => mix h Q (P u) := rfl
  have hn : visits.Nonempty := ⟨_,rfl⟩
  let s : Set Record := {z | z.1 = cue}
  have hw (u : Bool) : chance (P u) s = if u then 0 else 1 := by
    change (Measure.dirac (trace x target cue u true)).real s = _
    rw [measureReal_def,Measure.dirac_apply' _ (Set.to_countable s).measurableSet]
    cases u <;>cases cue <;>simp [s,indicator,trace,action,best,forecast]
  have hm : 1 ∈ effects visits P := by
    refine ⟨(true,false),rfl,s,(Set.to_countable s).measurableSet,?_⟩
    simp [hw]
  have hu := supremum P hn
  have hx : sSup (effects visits P) = 1 :=
    le_antisymm (hu.2 (fun z hz => (bound P z hz).2)) (hu.1 hm)
  rw [he,scales P hn Q h]
  simp [strength,hn,hx]

end RenewableSelfRevision.Bridge
