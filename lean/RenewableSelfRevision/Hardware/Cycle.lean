import RenewableSelfRevision.Hardware.Collar
import RenewableSelfRevision.Hardware.Wet

open Set Real
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Two additions on a held starter, then paid local displacements. -/
def movable (starter firstLayer secondLayer : Bool) (motions : List Bool) :=
  starter && firstLayer && secondLayer && motions.all id

def pressure (closed old new : Bool) := if closed then new else old

theorem protected_body (motion : List Bool) :
    movable false true true motion = false ∧ movable true false true motion = false ∧
    movable true true false motion = false ∧
    pressure false true false = true ∧ pressure false false true = false ∧
    pressure true true false = false ∧ pressure true false true = true ∧
    (movable true true true motion = true ↔ ∀ b ∈ motion, b = true) := by
  simp [movable,pressure]

def reserve (B D I a : ℝ) (success : Bool) : Option ℝ :=
  if D ≤ B-a+(if success then I else 0) then
    some (min B (B-a+(if success then I else 0)-D)) else none

theorem service {A B D I : ℝ} (hb : A < B) (hd : B < D) (hi : D+A < I)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) A) :
    0 < B-a ∧ reserve B D I a false = none ∧ reserve B D I a true = some B := by
  have hh : 0 < B := ha.1.trans_lt (ha.2.trans_lt hb)
  refine ⟨sub_pos.mpr (ha.2.trans_lt hb),?_,?_⟩
  · simp [reserve,show B-a < D by linarith [ha.1]]
  simp [reserve,show D ≤ B-a+I by linarith [ha.2],
    show B ≤ B-a+I-D by linarith [ha.2]]

theorem dimension {A : ℝ} (ha : 0 < A) {a : ℝ} (hh : a ∈ Icc (0:ℝ) A) :
    0 < 2*A-a ∧ reserve (2*A) (3*A) (5*A) a false = none ∧
    reserve (2*A) (3*A) (5*A) a true = some (2*A) :=
  service (by linarith) (by linarith) (by linarith) hh

/-- Only steps with successful service and return of the starter are retained.
The pressurised stock is available before the arrest bit is sampled. -/
structure Dry where
  held : Bool
  live : Bool
  refill : Bool

def go (b : Bool) (r : Dry) := next b r.held r.refill

variable {V : Type*} (C : Collar V) (S : Finset V)

def physical : Bool → List Dry → Prop
  | _,[] => True
  | b,r::w =>
    (r.held → C.outer ∈ S) ∧ (r.live → draw b r.held ∧ C.link S) ∧
      (r.refill → C.recess ∈ S) ∧ physical (go b r) w

def tally (w : List Dry) := (w.filter Dry.live).length

theorem no_feed {b : Bool} {w : List Dry} (h : physical C S b w)
    (hz : C.recess ∉ S) : tally w ≤ b.toNat := by
  induction w generalizing b with
  | nil => simp [tally]
  | cons r w ih =>
    obtain ⟨_,hl,hr,hw⟩ := h
    have hg := ih hw
    have hh : r.refill = false := Bool.eq_false_iff.mpr (fun x => hz (hr x))
    cases r with
    | mk a z f =>
      cases b <;> cases a <;> cases f <;> cases z <;>
        simp [tally,go,next,draw] at * <;> first | contradiction | assumption | skip
      have : w.filter Dry.live = [] := by simpa using hg
      simp [this]

def tests (w : List Dry) : Need → Prop
  | .blind => w ≠ []
  | .arrest => ∃ r ∈ w, r.held
  | .signal => 1 ≤ tally w
  | .renew => 2 ≤ tally w

theorem necessary {b : Bool} {w : List Dry} (h : physical C S b w)
    (ho : C.port ∈ S) (e : Need) (ht : tests w e) :
    C.permits S e := by
  have he (r : Dry) (hr : r ∈ w) :
      (r.held → C.outer ∈ S) ∧ (r.live → C.link S) := by
    clear ht
    induction w generalizing b with
    | nil => simp at hr
    | cons j w ih =>
      obtain ⟨hj,hl,_,hw⟩ := h
      rcases List.mem_cons.mp hr with rfl|h'
      · exact ⟨hj,fun x => (hl x).2⟩
      exact ih hw h'
  have hl (hp : 1 ≤ tally w) : C.link S := by
    obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp hp
    obtain ⟨hh,hj⟩ := List.mem_filter.mp hr
    exact (he _ hh).2 hj
  cases e with
  | blind => exact ho
  | arrest => obtain ⟨r,hr,hq⟩ := ht;exact ⟨ho,(he _ hr).1 hq⟩
  | signal => exact hl ht
  | renew =>
    have hh : 2 ≤ tally w := ht
    refine ⟨hl (by omega),?_⟩
    by_contra hf
    have hu := no_feed C S h hf
    cases b <;> simp at hu <;> omega

end RenewableSelfRevision.Hardware.Bearing

namespace RenewableSelfRevision.Hardware.Bearing
open scoped Classical

def pass : Dry := ⟨false,false,false⟩
def stop : Dry := ⟨true,false,false⟩
def pulse : Dry := ⟨true,true,false⟩
def reboot : Dry := ⟨true,true,true⟩

/-- Only one pass is used before the first powered arrest. -/
def route (n : ℕ) : Need → Bool × List Dry
  | .blind => (false,[pass])
  | .arrest => (false,[pass,stop])
  | .signal => (true,[pass,pulse])
  | .renew => (true,pass::List.replicate (n+2) reboot)

variable {V : Type*} (C : Collar V)

theorem productive {S : Finset V} (ho : C.outer ∈ S) (hl : C.link S)
    (hr : C.recess ∈ S) (n : ℕ) :
    physical C S true (List.replicate n reboot) ∧
    tally (List.replicate n reboot) = n := by
  induction n with
  | zero => simp [physical,tally]
  | succ n ih =>
    obtain ⟨hh,hj⟩ := ih
    rw [List.replicate_succ]
    simp [physical,ho,hr,hl,draw,reboot,go,next] at *
    refine ⟨hh,?_⟩
    simp [tally]

theorem prepared (e : Need) (n : ℕ) (p : C.graph.Walk C.outer C.port) :
    let S := C.sitesFor p e
    C.port ∈ S ∧ physical C S (route n e).1 (route n e).2 ∧ tests (route n e).2 e := by
  have hp : C.port ∈ p.support := p.end_mem_support
  have ho : C.outer ∈ p.support := p.start_mem_support
  cases e with
  | blind => simp [route,Collar.sitesFor,physical,pass,tests]
  | arrest => simp [route,Collar.sitesFor,physical,pass,stop,tests]
  | signal =>
    have hl : C.link p.support.toFinset := ⟨p,fun _ h => List.mem_toFinset.mpr h⟩
    simp [route,Collar.sitesFor,physical,pass,pulse,tests,hp,ho,hl,tally,go,next,draw]
  | renew =>
    obtain ⟨hh,hj⟩ := productive C (S:=insert C.recess p.support.toFinset)
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ho))
      ⟨p,fun _ h => Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)⟩ (Finset.mem_insert_self ..) (n+2)
    refine ⟨Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp),?_,?_⟩
    · simpa [route,physical,pass,next,go] using hh
    simp [route,tests,tally,pass] at *
    omega

end RenewableSelfRevision.Hardware.Bearing
