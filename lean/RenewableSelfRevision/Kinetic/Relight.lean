import RenewableSelfRevision.Kinetic.Supply
import RenewableSelfRevision.Chamber.Latch

/-! The monitor sees the actual post-debit stock. The first accepted
cycle refills before rebuild, when the apparatus is still absent. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun
open scoped Classical

def pool (z : Z) := atWork z (z.work-(price.read+price.monitor))
def needed (z : Z) := deficit cap price z
def level (z : Z) := atWork z cap.work
def record (z : Z) (c : Bool) :=
  checked price cap.work (visible (pool z))
    ((filling (O:=Unit) (pool z) c (needed z)).map (fun s => signal s.e))

theorem inputs (e c : Bool) (x : Z) (n : ℕ) :
    ∀ s ∈ filling (O:=Unit) x c n, positive e s := by
  induction n generalizing x with
  | zero => simp [filling]
  | succ n ih =>
    rw [filling,List.forall_mem_cons]
    exact ⟨zero_lt_one,ih _⟩

theorem refill_paid (c e : Bool) (z : Z) (hz : Bounded cap z)
    (hl : Live cap z) (ha : z.active = some c) (hw : price.read+price.monitor ≤ z.work) :
    paid e z (refillWord cap price z c) (level z) ∧
    tally takes (refillWord cap price z c) = needed z ∧ needed z ≤ cap.work ∧
    record z c = some (visible (level z)) := by
  obtain ⟨hp,ht⟩ := perform hz hl ha hw
  have hc : Bounded cap (pool z) := ⟨(Nat.sub_le _ _).trans hz.1,hz.2⟩
  have he : (pool z).work + needed z = cap.work := Nat.add_sub_of_le hc.1
  have hn : needed z ≤ cap.work := Nat.sub_le _ _
  refine ⟨⟨hp,?_⟩,ht,hn,?_⟩
  · rw [refillWord,List.forall_mem_cons]
    exact ⟨by simp [positive,rate,issue,driver,clocks],inputs _ _ _ _⟩
  have hm := paid_refill_monitor price hc hl ha he.le hn
  rw [he] at hm
  exact hm

def finish (c : Bool) : Entry := ⟨level (after c),c,.reaction .rebuild⟩
def restored (c : Bool) :=
  refillWord cap price (after c) c ++ [finish c]
def leg (c : Bool) := lead c ++ service c ++ restored (!c)

theorem close_loop (c e : Bool) :
    paid e (after c) (restored c) (source c) ∧
    (after c).work = 3 ∧ (pool (after c)).work = 1 ∧ needed (after c) = 10 ∧
    record (after c) c = some (visible (level (after c))) ∧
    (level (after c)).kit = false ∧ (level (after c)).work = 11 := by
  obtain ⟨hp,_,_,hm⟩ := refill_paid c e (after c)
    (by cases c <;> simp [Bounded,after,moved,cap,bounds])
    (by simp [Live,after,moved,cap,bounds]) rfl (by exact Nat.le_of_sub_eq_zero rfl)
  refine ⟨hp.append ⟨?_,?_⟩,rfl,rfl,rfl,hm,rfl,rfl⟩
  · simp only [head_step,nil,gate]
    cases c <;> simp [finish,level,atWork,source,after,Bounded,cap,bounds,Live,cell,moved,out,
      edit,react,price,enabled,Chamber.guard,cost,fee,input,slots,funext_iff]
  simp [finish,positive,rate,issue,action,driver,clocks]

theorem returns (c e : Bool) : paid e (source c) (leg c) (source (!c)) :=
  ((opening c e).append (active c e)).append (close_loop (!c) e).1

theorem bill (c : Bool) :
    (leg c).length = 19 ∧ tally takes (leg c) = 10 ∧
    tally (physical price) (leg c) = 9 ∧ tally (billed price .control) (leg c) = 1 ∧
    tally copies (leg c) = 1 ∧ tally promoted (leg c) = 1 ∧ tally built (leg c) = 1 :=
  by simp [leg,lead,service,restored,finish,refillWord,deficit,cap,bounds,after,moved,
    price,filling,tally,takes,input,physical,fee,billed,copies,promoted,built]

theorem waiting (c : Bool) :
    ∀ s ∈ (leg c).tail, s.src.spare ≠ none ∨ s.src.kit = false := by
  simp [leg,lead,service,restored,finish,refillWord,deficit,cap,bounds,after,moved,
    during,asked,cell,out,edit,react,price,filling,atWork,level]

end RenewableSelfRevision.Kinetic.Relight
