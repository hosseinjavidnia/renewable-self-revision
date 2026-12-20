import RenewableSelfRevision.Ensemble.BearingCounter

open Real Set Matrix Finset
open RenewableSelfRevision.Formation.Supply RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive

/-- Greedy one-pocket support and actual counter evaluation at fixed words. -/
def supported : Bool → List Command → Prop
  | _, [] => True
  | h, x::w => 0 < balanced.pulse h x ∧ supported (next h x.1 x.2.1) w

def credit (fresh : Bool) : Bool → Bool → List Command → ℝ
  | _, _, [] => 0
  | last, h, x::w =>
    award fresh x.2.1 (turnCode last h x) +
      credit fresh (face h x) (next h x.1 x.2.1) w

def qualifies (two fresh : Bool) (w : List Command) :=
  width two (credit fresh true true w - w.length *
    ((if fresh then Stationary.d^2 else Stationary.d)*Stationary.omega)) ≤ w.length*0.05

def active (y : Bool) : Command := (true,y,false,true)
def idle : Command := (false,true,true,true)
def one : List Command := [active true,idle,idle,idle,idle,idle]
def two : List Command := [active false,idle,active false,idle,idle,idle]

theorem witnesses :
    supported true one ∧ supported true two ∧
    credit false true true one = 1 ∧ credit true true true one = 1 ∧
    credit false true true two = 2 ∧ credit true true true two = 0 := by
  norm_num [one,two,active,idle,supported,credit,pulse,face,draw,next,turnCode,
    award,balanced,measured,bern,times,stroke,Stationary.d]

theorem distinct (s : Bool) :
    supported true one ∧ supported true two ∧
    qualifies s true one ∧ ¬ qualifies s false one ∧
    qualifies s false two ∧ ¬ qualifies s true two := by
  obtain ⟨h1,h2,u,v,w,z⟩ := witnesses
  refine ⟨h1,h2,?_⟩
  have he : one.length = 6 := rfl
  have hf : two.length = 6 := rfl
  cases s <;> norm_num [qualifies,width,u,v,w,z,he,hf,Stationary.d,Stationary.omega]

end RenewableSelfRevision.Ensemble.Drive
