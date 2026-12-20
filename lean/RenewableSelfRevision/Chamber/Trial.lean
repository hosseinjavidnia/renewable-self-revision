import RenewableSelfRevision.Chamber.Separate
import RenewableSelfRevision.Renewal.Seat

/-! The two probe outcomes have distinct physical effects on the
continuation. All selection inputs are internal after the timer is paid. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun
open Predictor Real

def probe (c : Bool) := cell c 5 1 (some (!c)) true true
def tested (c v : Bool) :=
  out price ⟨probe c,c,.reaction (.probe (!c) v)⟩
def select (c : Bool) (x : Z) :=
  if x.trial (!c) true = 1 then Command.promote else .discard

theorem both (c v : Bool) :
    Enabled bounds price ⟨probe c,c,.reaction (.probe (!c) v)⟩ := by
  simp only [on]
  cases c <;> cases v <;> simp [probe,Bounded,bounds,Live,cell,out,
    edit,react,price,enabled,guard,cost,fee,input,slots]

theorem decision (c : Bool) :
    tested c true = prepared c ∧
    select c (tested c true) = .promote ∧ select c (tested c false) = .discard ∧
    Enabled bounds price ⟨tested c true,c,.reaction (.promote (!c))⟩ ∧
    Enabled bounds price ⟨tested c false,c,.reaction (.discard (!c))⟩ := by
  simp only [on]
  cases c <;> simp [select,tested,prepared,probe,Bounded,bounds,Live,cell,out,
    edit,react,price,enabled,guard,cost,fee,input,slots,funext_iff]

def signalRate (c e v : Bool) (b g : ℝ) :=
  hazard bounds price mix (clocks e b g) .test (probe c) (.probe (!c) v)

theorem signal_rates (c e : Bool) (b g : ℝ) :
    signalRate c e true b g = catalytic (!c) e ∧
    signalRate c e false b g = 1 ∧
    hazard bounds price mix (clocks e b g) .wait (installed (!c)) (.repair ()) =
      catalytic (!c) e := by
  have hp : Enabled bounds price (fixDuty (!c)) :=
    (fixed_paid c).each _ (by simp)
  have he := enabled_rate mix (clocks e b g) .wait (!c) (x:=installed (!c))
    (l:=.repair ()) hp
  refine ⟨?_,?_,he⟩
  · rw [signalRate,enabled_rate _ _ _ _ (both _ _)]
    cases c <;> cases e <;> norm_num [rate,clocks,catalytic]
  rw [signalRate,enabled_rate _ _ _ _ (both _ _)]
  cases c <;> cases e <;> norm_num [rate,clocks,catalytic]

def conditional_signal (c e : Bool) (b g : ℝ) :=
  signalRate c e true b g / (signalRate c e true b g + signalRate c e false b g)

theorem informative (c : Bool) (b g : ℝ) {t : ℝ} (ht : 0 < t) :
    conditional_signal c (!c) b g = 3/4 ∧ conditional_signal c c b g = 1/4 ∧
    Renewal.pulse (catalytic (!c) c) 1 t < Renewal.pulse (catalytic c c) 1 t ∧
    Renewal.pulse (catalytic c (!c)) 1 t < Renewal.pulse (catalytic (!c) (!c)) 1 t := by
  have h (e) : conditional_signal c e b g = catalytic (!c) e / (catalytic (!c) e + 1) := by
    rw [conditional_signal,(signal_rates c e b g).1,(signal_rates c e b g).2.1]
  rw [h,h]
  have hs := Renewal.pulse_strict (k:=1/3) (k':=3) (b:=1)
    (by norm_num) (by norm_num) (by norm_num) ht
  cases c <;> norm_num [catalytic] at * <;> exact hs

end TestRun
end RenewableSelfRevision.Chamber
