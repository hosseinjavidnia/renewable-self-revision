import RenewableSelfRevision.Kinetic.Relight

/-! With or without the spare, the old constructor can close the
trial, deliver the needed repair and recover full stock. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun
open scoped Classical

def signal (c : Bool) : Option Bool → Entry
  | none => ⟨during c,c,.reaction .quench⟩
  | some v => ⟨during c,c,.reaction (.probe (!c) v)⟩

def hold (c : Bool) (v : Option Bool) (keep : Bool) :=
  if keep then out price (signal c v) else remove (out price (signal c v))

def old (x : Z) (c : Bool) : List Entry :=
  [⟨x,c,.reaction (.repair ())⟩,
   ⟨out price ⟨x,c,.reaction (.repair ())⟩,c,.reaction .close⟩]

def dropSpare (x : Z) (c : Bool) : Entry := ⟨x,c,.reaction (.discard (!c))⟩
def recoverOld (x : Z) (c keep : Bool) : List Entry :=
  if keep then dropSpare x c :: old (out price (dropSpare x c)) c else old x c

def regained (c keep : Bool) := cell c (if keep then 2 else 3) 0

theorem signal_paid (c e : Bool) (v : Option Bool) :
    paid e (during c) [signal c v] (hold c v true) := by
  refine ⟨?_,?_⟩
  · simp only [head_step,nil,gate]
    cases v <;> simp [hold,signal,during,Bounded,cap,bounds,Live,cell,out,
      edit,react,price,enabled,Chamber.guard,cost,fee,input,slots]; grind
  cases v with
  | none => simp [signal,positive,rate,issue,action,driver,clocks]
  | some v =>
    cases c <;> cases v <;> cases e <;>
      norm_num [signal,positive,rate,issue,action,driver,clocks,catalytic]

theorem old_paid (c e keep : Bool) (v : Option Bool) :
    paid e (hold c v keep) (recoverOld (hold c v keep) c keep) (regained c keep) := by
  refine ⟨?_,?_⟩
  · cases keep <;> simp only [recoverOld,if_true,Bool.false_eq_true,if_false,old,head_step,nil,gate]
    all_goals
      cases v <;> simp [hold,dropSpare,remove,regained,signal,during,Bounded,cap,bounds,Live,cell,out,
        edit,react,price,enabled,Chamber.guard,cost,fee,input,slots,funext_iff]; grind
  cases keep <;> simp [recoverOld,dropSpare,old,positive,rate,issue,action,driver,clocks,cat_pos]

theorem restore_old (c e keep : Bool) (v : Option Bool) :
    paid e (hold c v keep) (recoverOld (hold c v keep) c keep ++
      refillWord cap price (regained c keep) c) (cell c 11 0) ∧
    record (regained c keep) c = some (visible (cell c 11 0)) ∧
    (cell c 11 0).trial = 0 ∧ canStage cap price mix (driver e) (cell c 11 0) := by
  obtain ⟨hp,_,_,hm⟩ := refill_paid c e (regained c keep)
    (by cases keep <;> simp [Bounded,regained,cell,cap,bounds])
    (by simp [Live,regained,cell,cap,bounds]) rfl
    (by cases keep <;> simp [regained,cell,price])
  have hx : Bounded cap (cell c 11 0) := by simp [cell,Bounded,cap,bounds]
  have hl : Live cap (cell c 11 0) := by simp [cell,Live,cap,bounds]
  refine ⟨(old_paid c e keep v).append hp,hm,?_,?_⟩
  · funext i b; simp [cell]
  rw [stage_iff (c:=c) hx hl rfl]
  exact ⟨rfl,rfl,by exact Nat.le_of_sub_eq_zero rfl,!c,by simp [driver,clocks,mix]⟩

theorem old_duty (c e : Bool) :
    ∀ x ∈ ({during c,remove (during c)} : Set Z),
      hazard cap price mix (driver e) .wait x (.repair ()) = catalytic c e ∧
      hazard cap price mix (driver e) .wait x .input = 1 ∧
      ¬Live cap {x with active := none} := by
  intro x hx
  have ha : Enabled cap price ⟨x,c,.reaction (.repair ())⟩ ∧
      Enabled cap price ⟨x,c,.reaction .input⟩ := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp only [gate] <;>
      simp [during,remove,Bounded,cap,bounds,Live,cell,out,edit,react,price,enabled,
        Chamber.guard,cost,fee,input,slots]
  rw [enabled_rate _ _ _ _ ha.1,enabled_rate _ _ _ _ ha.2]
  exact ⟨rfl,rfl,fun h => Bool.false_ne_true h.1⟩

end RenewableSelfRevision.Kinetic.Relight
