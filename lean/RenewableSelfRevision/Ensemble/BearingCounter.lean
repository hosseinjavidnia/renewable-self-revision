import RenewableSelfRevision.Ensemble.BearingPulse

open Real Set Matrix Finset
open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity RenewableSelfRevision.Formation.Supply RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive

def turnCode (last act : Bool) (x : Command) :=
  draw act x.1 && x.2.2.2 && decide (last ≠ x.2.2.1)

theorem true_change (last act : Bool) (x : Command) :
    turnCode last act x ↔
      draw act x.1 ∧ last ≠ x.2.2.1 ∧ face act x = x.2.2.1 := by
  rcases x with ⟨f,y,b,z⟩
  cases b <;> cases z <;> cases h : draw act f <;> simp [turnCode,face,times,h]

theorem coins (y : Bool) : service.coin y = bern balanced.q y := by
  have he : service.d = balanced.q := paid_values.2.1
  simp [coin,he,bern]

set_option maxHeartbeats 1500000 in
theorem row (last act f y : Bool) (g : Bool → ℝ) :
    (∑ e : Bool, ∑ z : Bool, balanced.pulse act (f,y,e,z) *
      g (turnCode last act (f,y,e,z))) =
    ∑ j : Bool, service.probability branch () act (f,y,j) * g (draw act f && j) := by
  cases f
  · have hh (j : Bool) : service.probability branch () act (false,y,j) =
        service.a*service.coin y*branch.eigen.q () j := by
      simpa [probability,missed] using service.passive branch () j y
    simp only [hh,draw,Bool.and_false,Bool.false_and,←sum_mul,←mul_sum,Block.Eigen.q_total,
      coins]
    cases y <;> simp [pulse,face,draw,turnCode,stroke,bern,a,service,Rates.base,direct] <;> ring
  cases act
  · have hh (j : Bool) : service.probability branch () false (true,y,j) =
        service.u*service.b*service.coin y*branch.eigen.q () j := rfl
    simp only [hh,draw,Bool.false_and,←sum_mul,←mul_sum,Block.Eigen.q_total,coins]
    cases y <;> simp [pulse,face,draw,turnCode,stroke,bern,service,Rates.base,direct] <;> ring
  have hh (j : Bool) : service.probability branch () true (true,y,j) =
      service.u*service.coin y*branch.p () j := by
    simpa [probability,missed] using service.deployed branch root () j y
  simp only [hh,coins]
  cases y <;> cases last <;> simp [pulse,face,draw,turnCode,stroke,bern,service,branch,
    Rates.flip,test,v,times] <;> field_simp [balanced.hu.1.ne'] <;> ring

def award (fresh y changed : Bool) : ℝ := if changed && (!fresh || y) then 1 else 0

def step (B reserve r : ℝ) (fresh : Bool) (V : Bool → ℝ → ℝ → ℝ)
    (last : Bool) (k z : ℝ) (act : Bool) :=
  ∑ x : Command, if reserve ≤ k - flag (draw act x.1) then balanced.pulse act x *
    V (face act x) (min B (k - flag (draw act x.1) + flag x.2.1))
      (z+(award fresh x.2.1 (turnCode last act x)-r))
  else 0

theorem collapse (B reserve r : ℝ) (fresh : Bool) (V : Unit → ℝ → ℝ → ℝ)
    (last : Bool) (k z : ℝ) (act : Bool) :
    step B reserve r fresh (fun _ => V ()) last k z act =
    service.continuation branch tag B reserve r fresh V () k z act := by
  simp only [step,continuation,Fintype.sum_prod_type,draw,pays]
  refine sum_congr rfl fun f _ => sum_congr rfl fun y _ => ?_
  by_cases hk : reserve ≤ k - flag (act && f)
  · simp only [if_pos hk]
    rw [row last act f y (fun c => V () (min B (k - flag (act && f) + flag y))
      (z+(award fresh y c-r)))]
    refine sum_congr rfl fun j _ => ?_
    have he : award fresh y (draw act f && j)-r = mark tag r fresh () act (f,y,j) := by
      cases act <;> cases f <;> cases y <;> cases fresh <;> cases j <;>
        simp [award,mark,event,flag,tag,draw]
    rw [he]
    rfl
  simp [hk]

end RenewableSelfRevision.Ensemble.Drive

namespace RenewableSelfRevision.Ensemble.Drive
def process (B reserve r : ℝ) (fresh free : Bool) (test : ℝ → Prop) :
    ℕ → Bool → ℝ → ℝ → ℝ
  | 0, _, _, z => if test z then 1 else 0
  | n+1,last,k,z =>
    let f := step B reserve r fresh (process B reserve r fresh free test n) last k z
    let greedy := f (decide (1 ≤ k))
    if free then max greedy (f false) else greedy

theorem experiment (B reserve r : ℝ) (fresh free : Bool) (test : ℝ → Prop)
    (n : ℕ) :
    process B reserve r fresh free test n =
      fun _ => service.play branch tag B reserve r fresh free test n () := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext last k z
    rw [process,play,ih]
    simp only [collapse]

def monitor (last fresh free two : Bool) (reserve : ℝ) : Entry.Experiment :=
  fun B ε n => process B reserve ((if fresh then Stationary.d^2 else Stationary.d)*Stationary.omega)
    fresh free (fun z => width two z ≤ n*ε) n last 1 0

theorem physical_currents (last fresh free two : Bool) (reserve : ℝ)
    (hr : reserve ∈ Icc (0:ℝ) 1) :
    Soft.costLimit (monitor last fresh free two reserve) (log 0.656784)
      (if fresh then Stationary.fresh else Stationary.turn) := by
  obtain ⟨he,h⟩ := counts reserve hr fresh free two
  have hh : monitor last fresh free two reserve =
      service.observed branch () tag () reserve fresh free (width two) := by
    funext B ε n
    rw [monitor,observed,he,experiment]
  exact hh.symm ▸ h

end RenewableSelfRevision.Ensemble.Drive
