import RenewableSelfRevision.Hardware.Layers

namespace RenewableSelfRevision.Hardware.Tape

open scoped Classical
/- A fixed finite number of simulated positions. In a scan the control
carries their marked symbols and both boundary flags, never an address. -/
variable {A H Q I : Type*}

abbrev Read (A : Type*) := A × Bool × Bool

def sample (t : H → ℕ → A) (p : H → ℕ) (n i : ℕ) (h : H) :=
  if i = p h then some (t h i,before i,after n i) else none

def scan (s : ℕ → H → Option (Read A)) (blank : A) : ℕ → H → Read A
  | 0, _ => (blank,false,false)
  | j+1,h => (s j h).getD (scan s blank j h)

theorem scanned (t : H → ℕ → A) (p : H → ℕ) (n : ℕ) (blank : A) (j : ℕ) (h : H)
    (hp : p h < j) : scan (sample t p n) blank j h = (t h (p h),before (p h),after n (p h)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = p h
    · simp [scan,sample,he]
    rw [scan,sample,if_neg he,Option.getD_none]
    exact ih (by omega)

abbrev Multi (A H Q I : Type*) := Q → I → (H → Read A) → Q × (H → A × Dir)

def issue (cmd : A × Dir) : Rule A Unit Unit := fun _ _ _ _ _ => (cmd.1,(),cmd.2)

def sendHead (n p : ℕ) (t : ℕ → A) (cmd : A × Dir) :=
  collect (stage (issue cmd) n () (pack t p ())) n

theorem multi (f : Multi A H Q I) (t : H → ℕ → A) (p : H → ℕ) (n : ℕ) (blank : A)
    (q : Q) (port : I) (hp : ∀ h, p h < n) :
    let actual := f q port (scan (sample t p n) blank n)
    let targetWord := f q port (fun h => (t h (p h),before (p h),after n (p h)))
    actual.1 = targetWord.1 ∧ ∀ h, let d := shift (before (p h)) (after n (p h)) (targetWord.2 h).2
    target (p h) d < n ∧
    sendHead n (p h) (t h) (actual.2 h) =
      pack (Function.update (t h) (p h) (targetWord.2 h).1) (target (p h) d) () := by
  have he := funext fun h => scanned t p n blank n h (hp h)
  rw [he]
  exact ⟨rfl,fun h => single (issue _) (hp h) () () (t h)⟩

/-- A read sweep and return, then an update sweep and return. The second
sweep writes commands from the finite control into the *old* marked cells.
Local loading and simultaneous latching complete the moves. -/
def moves (n : ℕ) := 4*(n-1)+2

theorem linear {n : ℕ} (hn : 0 < n) : moves n ≤ 4*n := by unfold moves; omega

/-- Each scan step and command decode uses fixed finite tables. -/
theorem scan_tables [Fintype A] [Fintype H] [Fintype Q] [Fintype I] (f : Multi A H Q I) :
    (∃ d, Built (fun x : (H → Option (Read A)) × (H → Read A) =>
      fun h => (x.1 h).getD (x.2 h)) d) ∧
    (∃ d, Built (fun x : Q × I × (H → Read A) => f x.1 x.2.1 x.2.2) d) ∧
    (∃ d, Built (fun x : (A × Dir) × Raw A Unit Unit => listen (issue x.1) x.2) d) :=
  ⟨built _,built _,built _⟩

end RenewableSelfRevision.Hardware.Tape
