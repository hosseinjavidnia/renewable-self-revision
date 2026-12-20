import RenewableSelfRevision.Founding.Reentry
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
open Guard Outcome
variable (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ)

def stopped (x : d.Cache) (e : Bool) :=
  d.delivered R x e \ d.admitted R D x e

theorem split_pay (x : d.Cache) (e : Bool) (V : Option d.Cache → ℝ) :
    let T := d.operating R D
    let C := d.matchedAll.latchAt R D
    d.pay (d.delivered R x e) (fun w => V (C.after x e w)) =
       (∑ z, T.fibre x e (T.restore x e) z * V (some z)) +
       d.μ.real (d.stopped R D x e)*V none := by
  intro T C
  have hh (z) : T.fibre x e (T.restore x e) z =
      d.μ.real (d.admitted R D x e ∩ {w | (d.journal e R x D).endAt w 1 = z}) := rfl
  have hh' (z) := (hh z).trans (d.atoms _).symm
  rw [←d.atoms (d.stopped R D x e)]
  simp only [pay,hh',sum_mul]
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have h (z) : w ∈ d.admitted R D x e ∩ {w | (d.journal e R x D).endAt w 1 = z} ↔
      w ∈ d.admitted R D x e ∧ (d.journal e R x D).endAt w 1 = z := Iff.rfl
  by_cases hw : w ∈ d.admitted R D x e
  · have hj : C.after x e w = some ((d.journal e R x D).endAt w 1) := if_pos hw
    have hu := (d.operational R D x e).2 hw
    simp [h,hw,hj,hu,stopped,ite_mul]
  have hj : C.after x e w = none := if_neg hw
  simp [h,hw,hj,stopped]

def gap (x : d.Cache) := (d.μ.real (d.stopped R D x false)+d.μ.real (d.stopped R D x true))/2

theorem disintegrate (q : ℝ) (x : d.Cache) (V : Option d.Cache → Bool → ℝ) :
    let T := d.operating R D
    let C := d.matchedAll.latchAt R D
    (C.offered q x false V + C.offered q x true V)/2 =
      q*(T.K *ᵥ fun z => V (some z) true) x +
      (1-q)*(T.K *ᵥ fun z => V (some z) false) x +
      d.gap R D x*(q*V none true+(1-q)*V none false) := by
  intro T C
  have h (e) := d.split_pay R D x e (fun z => q*V z true+(1-q)*V z false)
  change (C.offered q x false V + C.offered q x true V)/2 = _
  rw [Closure.offered,Closure.offered,show C.shock = R from rfl,h false,h true]
  rw [add_add_add_comm,add_div]
  unfold gap
  congr 1
  · simp only [Readmission.K,mulVec,dotProduct,of_apply,←sum_add_distrib,
      mul_sum,Finset.sum_div]
    exact sum_congr rfl fun z _ => by ring
  ring

end RenewableSelfRevision.Recovery.Tape.Desk

