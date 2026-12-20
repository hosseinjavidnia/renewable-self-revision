import RenewableSelfRevision.Kinetic.Standby
import RenewableSelfRevision.Kinetic.First

/-! The selected old and new bearers have their actual chamber rates.
The cue remains informative even when *every* competing jump censors it. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun Learning Set First
open scoped Classical

def signalHazard (c e : Bool) := hazard cap price mix (driver e) .test (during c)
def other (c e : Bool) :=
  ∑ l ∈ Finset.univ.erase (.probe (!c) true), signalHazard c e l
def success (c e : Bool) (t : ℝ) :=
  (law (catalytic (!c) e) (other c e)).real
    (take (catalytic (!c) e) (other c e) (Iic t))

theorem signal_rates (c e : Bool) :
    signalHazard c e (.probe (!c) true) = catalytic (!c) e ∧
    signalHazard c e (.probe (!c) false) = 1 ∧
    hazard cap price mix (driver e) .wait (moved (!c) 4 1) (.repair ()) =
      catalytic (!c) e := by
  have hh (v : Bool) : Enabled cap price ⟨during c,c,.reaction (.probe (!c) v)⟩ :=
    (signal_paid c e (some v)).1.each _ (List.mem_singleton_self _)
  have he : Enabled cap price ⟨moved (!c) 4 1,!c,.reaction (.repair ())⟩ :=
    (active c e).1.each _ (by simp [service])
  unfold signalHazard
  rw [enabled_rate _ _ _ _ (hh true),enabled_rate _ _ _ _ (hh false),enabled_rate _ _ _ _ he]
  cases c <;> cases e <;> norm_num [driver,clocks,rate,catalytic]

theorem record_policy (c : Bool) :
    select c (asked c true) = .promote ∧
    select c (asked c false) = .discard ∧
    select c (out price (signal c none)) = .discard ∧
    (after (!c)).trial (!c) true = 1 ∧
    (level (after (!c))).trial (!c) true = 1 ∧
    ¬ Live cap {after (!c) with active := none} := by
  simp [select,asked,during,cell,out,signal,edit,react,after,moved,level,atWork,Live]

theorem other_pos (c e : Bool) : 0 < other c e := by
  have hp : 0 < signalHazard c e (.probe (!c) false) := by rw [(signal_rates c e).2.1]; norm_num
  have hn (l) : 0 ≤ signalHazard c e l :=
    hazard_nn _ _ _ (fun i => (legal_mix i).1) (kinetic _ zero_le_one zero_le_one) l
  exact hp.trans_le (Finset.single_le_sum (f:=signalHazard c e)
    (fun l _ => hn l) (by simp))

theorem other_le (c : Bool) : other c (!c) ≤ other c c := by
  refine Finset.sum_le_sum fun l hl => ?_
  have hne := (Finset.mem_erase.mp hl).1
  simp only [signalHazard,hazard,during,cell]
  split
  · cases l with
    | repair j => norm_num [rate,driver,clocks,catalytic]
    | probe i v =>
      cases c <;> cases i <;> cases v <;> first | exact absurd rfl hne | norm_num [driver,clocks,rate,catalytic]
    | _ => exact le_rfl
  exact le_rfl

theorem signal_strict (c : Bool) {t : ℝ} (ht : 0 < t) :
    success c c t < success c (!c) t := by
  rw [success,success,local_repair (cat_pos _ _).le (other_pos _ _) ht.le,
    local_repair (cat_pos _ _).le (other_pos _ _) ht.le]
  exact (repair_strict (cat_pos _ _).le (other_pos _ _).le ht
    (by cases c <;> norm_num [catalytic])).trans_le
      (repair_anti (cat_pos _ _).le ht.le (other_le c))

end RenewableSelfRevision.Kinetic.Relight
