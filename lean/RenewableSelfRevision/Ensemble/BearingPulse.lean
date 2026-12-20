import RenewableSelfRevision.Ensemble.Currents
import RenewableSelfRevision.Ensemble.Calibration
import RenewableSelfRevision.Ensemble.Measure

open Real Set Matrix Finset
open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity
open RenewableSelfRevision.Hardware.Bearing (Rates direct test)
open RenewableSelfRevision.Formation.Supply hiding d
open RenewableSelfRevision.Ensemble.Stationary (d omega)
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive

def balanced : Drive := { measured with q := d, hq := by norm_num [d],hq' := by norm_num [d] }

def service : Formation.Supply where
  b := balanced.base
  v := balanced.v
  u := balanced.u
  q := balanced.q
  hb := balanced.base_pos
  hv := balanced.excess
  hu := balanced.hu.1
  hu1 := balanced.hu.2
  hq := balanced.hq
  hq1 := balanced.hq'

theorem paid_values : service.R = 0.656784 ∧ service.d = d ∧ service.q = d ∧
    service.b = 0.48 ∧ service.u = 0.5 ∧ service.v = 0.833568 ∧
    balanced.flip/balanced.u = 0.415872 := by
  norm_num [service,R,c,a,Formation.Supply.d,Stationary.d,balanced,v,measured,Rates.base,
    Rates.flip,test,direct]

def branch : Block Unit Bool where
  p _ a := if a then balanced.flip/balanced.u else balanced.v-balanced.flip/balanced.u
  dest _ _ := ()
  nn i a := by
    cases a <;> norm_num [balanced,measured,v,Rates.flip,test]
  live _ := ⟨true,div_pos balanced.turn_pos balanced.hu.1⟩
  reach i j := .refl

def tag (_ : Unit) (a : Bool) : ℝ := if a then 1 else 0

def e : branch.Eigen where
  root := service.v
  v _ := 1
  pos := service.vpos
  positive _ := one_pos
  row i := by simp [service,Block.op_apply,branch]

theorem root : branch.eigen.root = service.v := branch.eigen.root_unique () e

theorem powered (i : Unit) (a : Bool) :
    branch.eigen.law.p i a = if a then omega else 1-omega := by
  rw [same_law _ _ e]
  cases a <;> norm_num [Block.Eigen.law,Block.Eigen.q,e,service,branch,
    balanced,measured,v,Rates.flip,test,Stationary.omega]

theorem frequency : mean tag () branch.eigen.law = omega ∧
    covariance tag tag () branch.eigen.law = omega*(1-omega) := by
  have he : branch.eigen.law.row tag = fun _ => omega := by
    funext i
    simp [Markov.Law.row,powered,tag]
  have hm : mean tag () branch.eigen.law = omega := by
    rw [Sensitivity.mean,he,Markov.Law.mean_constant]
  have hi (i : Unit) (a : Bool) : innovation tag () branch.eigen.law i a = tag i a-omega := by
    rw [innovation,hm,show branch.eigen.law.dest i a = i by rfl]
    ring
  refine ⟨hm,?_⟩
  rw [covariance,←branch.eigen.law.mean_constant () (omega*(1-omega))]
  apply congrArg
  funext i
  simp [Markov.Law.row,hi,powered,tag]
  ring

theorem counts (reserve : ℝ) (hr : reserve ∈ Icc (0:ℝ) 1) (fresh free two : Bool) :
    service.rate branch.eigen.law () tag fresh = (if fresh then d^2 else d)*omega ∧
    Soft.costLimit
      (service.observed branch () tag () reserve fresh free (width two)) (log 0.656784)
      (if fresh then Stationary.fresh else Stationary.turn) := by
  have hd := paid_values.2.1
  have h := (service.two_counts branch () tag root (paid_values.2.2.1.trans hd.symm)
    (fun _ x => by cases x <;> simp [tag]) ⟨(),true,div_pos balanced.turn_pos balanced.hu.1,rfl⟩)
  have he := h.2.2.2.2 () reserve hr fresh free two
  rw [amount,explained,frequency.1,frequency.2,hd,paid_values.1] at he
  refine ⟨?_,he⟩
  rw [Formation.Supply.rate,frequency.1,hd]
  cases fresh <;> simp [sq]

end RenewableSelfRevision.Ensemble.Drive
