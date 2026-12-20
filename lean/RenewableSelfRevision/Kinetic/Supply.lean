import RenewableSelfRevision.Chamber.Repeat

/-! A prepaid timed challenge, including a single incoming service
request during staging. Every physical branch uses the same prices. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun
open scoped Classical

def cap : Capacity Bool Unit := {bounds with work := 11}
def source (c : Bool) := cell c 9 0
def driver (e : Bool) := clocks e 1 1
def during (c : Bool) := cell c 6 1 (some (!c)) true true
def asked (c v : Bool) := out price ⟨during c,c,.reaction (.probe (!c) v)⟩
def after (c : Bool) := moved c 3 0

def lead (c : Bool) : List Entry :=
  [⟨source c,c,.reaction (.copy (!c))⟩,
   ⟨cell c 8 0 (some (!c)),c,.reaction (.load (!c))⟩,
   ⟨cell c 7 0 (some (!c)) true true,c,.instruction .control 0 ()⟩,
   ⟨cell c 6 0 (some (!c)) true true,c,.reaction (.harm ())⟩]

def service (c : Bool) : List Entry :=
  [⟨during c,c,.reaction (.probe (!c) true)⟩,
   ⟨asked c true,c,.reaction (.promote (!c))⟩,
   ⟨moved (!c) 4 1,!c,.reaction (.repair ())⟩]

def issue : Act → Command
  | .reaction (.discard _) => .discard
  | .reaction .close => .close
  | .reaction .readout => .sense
  | .reaction .quench => .quench
  | e => action e

def positive (e : Bool) (s : Entry) : Prop :=
  match s.e with
  | .reaction l => 0 < rate mix (driver e) (issue s.e) s.c l
  | .instruction .. => True

def paid (e : Bool) (x : Z) (w : List Entry) (y : Z) :=
  Steps cap price x w y ∧ ∀ s ∈ w, positive e s

theorem paid.append {e : Bool} {x y z : Z} {u w : List Entry}
    (h : paid e x u y) (k : paid e y w z) : paid e x (u++w) z :=
  ⟨h.1.append k.1,List.forall_mem_append.mpr ⟨h.2,k.2⟩⟩

theorem head_step {x y : Z} {s : Entry} {w : List Entry} :
    Steps cap price x (s::w) y ↔
      x = s.src ∧ Enabled cap price s ∧ Steps cap price (out price s) w y := by
  constructor
  · intro h
    cases h with
    | cons h ht => exact ⟨rfl,h,ht⟩
  rintro ⟨rfl,h,ht⟩
  exact .cons h ht

theorem nil {x y : Z} : Steps cap price x [] y ↔ x = y := by
  constructor
  · intro h
    cases h; rfl
  rintro rfl
  exact .nil _

theorem gate {s : Entry} :
    Enabled cap price s ↔ Bounded cap s.src ∧ Live cap s.src ∧
      s.src.active = some s.c ∧ enabled s.src s.e ∧ cost price s.c s.e ≤ s.src.work ∧
      Bounded cap (out price s) := by
  exact ⟨fun h => ⟨h.initial,h.live,h.token,h.enabledFrom,h.funded,h.fit⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

theorem opening (c e : Bool) :
    paid e (source c) (lead c) (during c) := by
  refine ⟨?_,?_⟩
  · simp only [lead,head_step,nil,gate]
    simp [source,during,Bounded,cap,bounds,Live,cell,out,edit,react,price,
      enabled,Chamber.guard,cost,fee,input,slots,funext_iff]
  simp [lead,positive,rate,issue,action,driver,clocks,mix]

theorem active (c e : Bool) :
    paid e (during c) (service c) (after (!c)) := by
  refine ⟨?_,?_⟩
  · simp only [service,head_step,nil,gate]
    cases c <;> simp [during,asked,after,Bounded,cap,bounds,Live,cell,moved,out,
      edit,react,price,enabled,Chamber.guard,cost,fee,input,slots,funext_iff,Bool.forall_bool]
  cases c <;> cases e <;> norm_num [service,positive,rate,issue,action,driver,clocks,catalytic]

theorem initiate (c e : Bool) :
    (source c).work = cap.work - (price.rebuild + price.erase) ∧
    Live cap (source c) ∧ (source c).kit = true ∧ (source c).trial = 0 ∧
    (source c).spare = none ∧ (source c).pocket = false ∧
    canStage cap price mix (driver e) (source c) := by
  have hx : Bounded cap (source c) := by simp [Bounded,source,cell,cap,bounds]
  have hl : Live cap (source c) := by simp [Live,source,cell,cap,bounds]
  refine ⟨rfl,hl,rfl,?_,rfl,rfl,?_⟩
  · funext i v; simp [source,cell]
  rw [stage_iff (c:=c) hx hl rfl]
  exact ⟨rfl,rfl,by exact Nat.le_of_sub_eq_zero rfl,!c,by simp [driver,clocks,mix]⟩

end RenewableSelfRevision.Kinetic.Relight
