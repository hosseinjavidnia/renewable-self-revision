import RenewableSelfRevision.Matched.Capability
import RenewableSelfRevision.Matched.Observation

/-! A paid activation contact can be moved outside the boundary at
unchanged functional cost. Cutting its internal counterpart distinguishes
the causes after a successful transfer. -/
noncomputable section
namespace RenewableSelfRevision.Matched.Press
open Renewal

inductive Source | internal | external

structure Job where
  power : ℕ
  blanks : ℕ
  challenge : Bool
  setting : Bool
  testOK : Bool
  latchOK : Bool
  spare : Bool

structure Chamber where
  seat : Bool
  stock : ℕ
  blanks : ℕ
  reserve : ℕ
  work : ℕ
  scrap : ℕ
  clock : ℕ

structure Report where
  supported : Bool
  built : Bool
  accepted : Bool
  changed : Bool
  elapsed : ℕ
  charged : ℕ

def active (s : Source) (m : Finset Bool) (x : Chamber) : Bool :=
  match s with
    | .internal => decide (x.seat ∉ m)
    | .external => true

/-- One commissioned carrier stays on duty until latching. Each offered
job requires one blank, one work packet to trigger the press, one for
forming the carrier and one for the protected check and latch cycle. -/
def perform (s : Source) (m : Finset Bool) (x : Chamber) (j : Job) : Chamber × Report :=
  let fuel := x.stock + j.power
  let material := x.blanks + j.blanks
  if active s m x && decide (3 ≤ fuel) && decide (1 ≤ material) then
    let pass := j.testOK && (j.setting == j.challenge) && j.latchOK
    let transfer := pass && !j.spare
    ({x with seat := if transfer then !x.seat else x.seat, stock := fuel-3,
             blanks := material-1, reserve := x.reserve + (pass && j.spare).toNat,
             work := x.work+3, scrap := x.scrap + (!(pass && j.spare)).toNat,
             clock := x.clock + 3},
     ⟨true,true,pass,transfer,3,3⟩)
  else
    ({x with stock := fuel, blanks := material, clock := x.clock+3},
      ⟨true,false,false,false,3,0⟩)

theorem account (s : Source) (m : Finset Bool) (x : Chamber) (j : Job) :
    let y := (perform s m x j).1
    let r := (perform s m x j).2
    y.stock + r.charged = x.stock+j.power ∧
    y.work = x.work+r.charged ∧ y.clock = x.clock+r.elapsed ∧
    y.blanks + y.reserve + y.scrap + 1 = x.blanks+j.blanks+x.reserve+x.scrap+1 ∧
    r.supported = true := by
  dsimp only [perform]
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    dsimp
    generalize (j.testOK && (j.setting == j.challenge) && j.latchOK && j.spare) = q
    cases q <;> simp <;> omega
  · simp

theorem intact (x : Chamber) (j : Job) :
    perform .internal ∅ x j = perform .external ∅ x j := by simp [perform,active]

def sequence (s : Source) : Chamber → List Job → Chamber × List Report
  | x, [] => (x,[])
  | x, j::w =>
    let p := perform s ∅ x j
    let q := sequence s p.1 w
    (q.1,p.2::q.2)

theorem intact_all (x : Chamber) (w : List Job) :
    sequence .internal x w = sequence .external x w := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih => simp only [sequence,intact,ih]

def opening (b : Bool) : Job := ⟨3,1,b,b,true,true,false⟩

theorem turn (x : Chamber) (b : Bool) :
    let y := (perform .internal ∅ x (opening b)).1
    y.seat = !x.seat ∧ y.stock = x.stock ∧ y.blanks = x.blanks ∧ y.work = x.work+3 ∧
    y.scrap = x.scrap+1 ∧ (perform .internal ∅ x (opening b)).2.changed = true := by
  have hf : 3 ≤ x.stock+3 := by omega
  have hm : 1 ≤ x.blanks+1 := by omega
  simp [perform,active,opening,hf,hm]

def test (s : Source) (x : Chamber) (b : Bool) (m : Finset Bool) : Set ℝ :=
  {if (perform s m x (opening b)).2.changed then 1 else 0}

theorem cut (x : Chamber) (b : Bool) :
    isCut (test .internal x b) {x.seat} ∧
    ¬disabling (test .external x b) {x.seat} := by
  have h (s : Source) (M) : ∀ a ∈ test s x b M, a ≤ 1 := by
    rintro a ha
    rw [Set.mem_singleton_iff.mp ha]
    split <;> norm_num
  constructor
  · constructor
    · rw [disabling_test (h .internal)]
      simp [test,perform,active,opening]
    · intro M hM hdis
      have hh := Finset.ssubset_singleton_iff.mp hM
      subst M
      exact hdis.1.ne' hdis.2
  · intro hd
    have hh : test .external x b {x.seat} = test .external x b ∅ := by
      simp [test,perform,active]
    exact hd.1.ne' (by rw [← hh]; exact hd.2)

theorem switched (x : Chamber) (b c : Bool) :
    let y := (perform .internal ∅ x (opening b)).1
    isCut (test .internal y c) {!x.seat} ∧
    ¬disabling (test .external y c) {!x.seat} := by
  have h := cut (perform .internal ∅ x (opening b)).1 c
  rw [(turn x b).1] at h
  exact h

theorem zero_gap (x : Chamber) (w : List Job)
    (score : Chamber × List Report → ℝ) :
    score (sequence .internal x w) - score (sequence .external x w) = 0 := by
  rw [intact_all,sub_self]

theorem paid_chain (x : Chamber) (w : List Bool) :
    let q := sequence .internal x (w.map opening)
    q.1.stock = x.stock ∧ q.1.blanks = x.blanks ∧ q.1.work = x.work + 3*w.length ∧
    q.1.scrap = x.scrap + w.length ∧ q.2.length = w.length ∧ ∀ r ∈ q.2, r.changed = true := by
  induction w generalizing x with
  | nil => simp [sequence]
  | cons b w ih =>
    obtain ⟨_,hs,hb,hw,hm,hc⟩ := turn x b
    specialize ih (perform .internal ∅ x (opening b)).1
    dsimp only at ih
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    simp only [List.map_cons,sequence,List.length_cons,h1,h2,h3,h4,h5,hs,hb,hw,hm,
      List.forall_mem_cons,hc]
    exact ⟨trivial,trivial,by omega,by omega,trivial,trivial,h6⟩

end RenewableSelfRevision.Matched.Press
