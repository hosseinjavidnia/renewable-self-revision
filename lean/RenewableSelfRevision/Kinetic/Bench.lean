import RenewableSelfRevision.Kinetic.Windows
import RenewableSelfRevision.Chamber.Schedule

/-! A one-type compartment for the single-cell precision witness.
One prepaid controller operation per attempt reserves the timer, quench,
decision and calibration storage before loading. All substrate reactions
and the final command read are charged separately. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Bench
open Chamber Set
open scoped Classical

abbrev Cell := State Unit Unit
abbrev Row := Chamber.Step Unit Unit Unit
abbrev Hardware := Capacity Unit Unit
abbrev Outcome := Option Bool

def charges (m : ℕ) : Price Unit Unit Unit :=
  ⟨fun _ _ => 1, fun _ => 1, fun _ => 1, 1,1,1,fun _ => 1,1,1,1,1,
    fun _ => m, fun _ => m⟩

theorem charged {m : ℕ} (hm : 0 < m) : Charged (charges m) := by
  constructor <;> simp [charges,hm]

def cap (n m : ℕ) : Hardware :=
  ⟨1+n*(4+m),n*m,fun _ => 1,fun _ _ => n,Set.univ⟩

def ready (w u : ℕ) (f : Bool → ℕ) (p : Bool := false) : Cell :=
  ⟨some (),some (),true,p,w,fun _ => 0,fun _ => f,u⟩

def initial (n m : ℕ) : Cell :=
  {ready (1+n*(4+m)) 0 0 with spare := none}

def issue (x : Cell) (v : Event Unit Unit Unit) : Row := ⟨x,(),v⟩

def build (n m : ℕ) := issue (initial n m) (.reaction (.copy ()))

def device (e : Outcome) : Label Unit Unit :=
  match e with | none => .quench | some b => .probe () b

def tally (f : Bool → ℕ) (e : Outcome) (b : Bool) :=
  if e = some b then f b + 1 else f b

def test (w u : ℕ) (f : Bool → ℕ) (e : Outcome) : Row :=
  issue (ready (w+3) u f true) (.reaction (device e))

def cycle (m w u i : ℕ) (f : Bool → ℕ) (e : Outcome) :=
  [issue (ready (w+(4+m)) u f) (.instruction .control i ()),
   issue (ready (w+4) (u+m) f) (.reaction (.load ())),
   test w (u+m) f e,
   issue (ready (w+2) (u+m) (tally f e)) (.reaction .readout)]

variable {n m w u : ℕ} {f : Bool → ℕ}

theorem start (n m : ℕ) :
    Steps (cap n m) (charges m) (initial n m) [build n m] (ready (n*(4+m)) 0 0) := by
  have he : Enabled (cap n m) (charges m) (build n m) := by
    constructor <;> simp [cap,charges,build,initial,issue,ready,enabled,edit,react,Live,Chamber.guard,
      input,cost,fee,out,slots,Chamber.Bounded] <;> positivity
  have ho : out (charges m) (build n m) = ready (n*(4+m)) 0 0 := by
    simp [out,charges,build,issue,initial,ready,cost,fee,input,slots,edit,react,add_comm]
  exact .cons he (by rw [ho]; exact .nil _)

theorem destination (hw : w+3 ≤ (cap n m).work) (hu : u ≤ n*m) (hf : ∀ b, f b < n)
    (e : Outcome) :
    Enabled (cap n m) (charges m) (test w u f e) ∧
    out (charges m) (test w u f e) = ready (w+2) u (tally f e) := by
  have hg (b) : f b ≤ n := (hf b).le
  have hi (b) : tally f e b ≤ n := by unfold tally; split; exact hf b; exact hg b
  have he : out (charges m) (test w u f e) = ready (w+2) u (tally f e) := by
    cases e with
    | none => simp [test,issue,out,device,edit,react,ready,input,slots,cost,fee,charges]; unfold tally; simp
    | some b => simp [test,issue,out,device,edit,react,ready,input,slots,cost,fee,charges]; unfold tally; simp
  refine ⟨?_,he⟩
  constructor
  · simpa [Chamber.Bounded,test,issue,ready,cap,hg] using And.intro hw (Int.ofNat_le.mpr hu)
  · simp [Live,test,issue,ready,cap]
  · rfl
  · cases e <;> simp [test,issue,device,enabled,Chamber.guard,ready]
  · cases e <;> simp [test,issue,device,cost,fee,charges,ready]
  rw [he]
  have hw' : w+2 ≤ (cap n m).work := by omega
  simpa [Chamber.Bounded,ready,cap,hi] using And.intro hw' (Int.ofNat_le.mpr hu)

end RenewableSelfRevision.Kinetic.Bench
