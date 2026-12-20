import RenewableSelfRevision.Placement.Coupled
import RenewableSelfRevision.Placement.Measurement

/-! Marginally matched change counts from the two independent lines.
The sign of the second mark matters even at perfect predictability. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Streams
open Energy Real Markov Coefficient Filter Topology Set
open scoped Classical RealInnerProductSpace
abbrev E := Tri.E
abbrev Slot := Bool × Bool

def law : Law Unit Slot where
  dest _ _ := ()
  p _ _ := 1/4
  nn _ _ := by norm_num
  total _ := by rw [Fintype.sum_prod_type]; norm_num
  reach i j := by cases i; cases j; exact Relation.ReflTransGen.refl

def sign (u : Bool) : ℝ := if u then 1 else -1
def driver (_ : Unit) (a : Slot) : E := WithLp.toLp 2 (fun i => if i then sign a.1 else sign a.2)
abbrev read := Tri.read
abbrev markMap := Tri.markMap

theorem cov (g h : E →L[ℝ] ℝ) :
    Joint.covariance law () driver g h =
      ∑ a, 1/4 * (g (driver () a) * h (driver () a)) := by
  have hw : law.weight () () = 1 := by simpa using law.weight_sum ()
  rw [Joint.covariance_eval,Fintype.sum_unique]
  change law.weight () () * _ = _
  rw [hw,one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : law.correct () driver () a = driver () a := add_sub_cancel_right _ _
  rw [he]
  rfl

theorem variances : Trace.variance law () driver read = fun _ => 1 := by
  funext i
  rw [Trace.variance,cov,Fintype.sum_prod_type]
  cases i <;> norm_num [driver,read,Tri.read,sign]

theorem independent : Trace.Independent law () driver read := by
  refine ⟨fun i => by rw [variances]; norm_num,?_⟩
  intro i j h
  rw [cov,Fintype.sum_prod_type]
  cases i <;> cases j <;> first | contradiction | norm_num [read,Tri.read,driver,sign]

theorem price_eval (j : Bool) (z : ℝ) (a : Slot) :
    priceMap (markMap j) z (driver () a) =
      (sign a.1 + (if j then -sign a.2 else sign a.2))/2 * z := by
  change markMap j (driver () a) * z = _
  congr 1
  cases j <;> norm_num [markMap,Tri.markMap,Tri.read,driver] <;> ring

theorem actual (j : Bool) (a : Slot) :
    markMap j (driver () a) = (transfers j ([a.1],[a.2]) : ℝ)-1 := by
  obtain ⟨u,v⟩ := a
  cases j <;> cases u <;> cases v <;>
    norm_num [markMap,Tri.markMap,Tri.read,driver,sign,transfers,count,recode,Line.switches]

theorem cross (j : Bool) (z : ℝ) (i : Bool) :
    Joint.cross law () driver read (markMap j) z i =
      if i then z/2 else if j then -z/2 else z/2 := by
  rw [Joint.cross,cov,Fintype.sum_prod_type]
  simp only [price_eval]
  cases i <;> cases j <;> norm_num [read,Tri.read,driver,sign] <;> ring

theorem mark_variance (j : Bool) (z : ℝ) :
    Joint.markVariance law () driver (markMap j) z = z^2/2 := by
  rw [Joint.markVariance,cov,Fintype.sum_prod_type]
  cases j <;> norm_num [price_eval,sign] <;> ring

theorem no_residual (j : Bool) : Trace.remaining law () driver read (markMap j) = 0 := by
  apply LinearMap.ext
  intro z
  have he := Trace.residual_norm law () driver read (markMap j) independent z
  rw [mark_variance,Fintype.sum_bool,variances,cross,cross] at he
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [he]
  cases j <;> norm_num <;> ring

theorem difference {a : Bool → ℝ} {γ : ℝ} (hg : Joint.Geometry (Icc 0 a) γ) :
    Joint.cost law () driver (markMap true) read (Icc 0 a) =
        Box.rate (fun _ => 1) a ↔ a true = a false := by
  have he := (Box.cancellation law () driver read (markMap true) independent hg).2.1
  rw [variances] at he
  rw [he]
  have hw := Trace.transpose_eval law () driver read (markMap true) (fun i => 1/a i) 1
  change (1:ℝ) * (Trace.transpose law () driver read (markMap true) (fun i => 1/a i)) = _ at hw
  rw [one_mul,Fintype.sum_bool,cross,cross] at hw
  rw [hw]
  have hp := hg.pos.trans_le (hg.box.2 true)
  have hn := hg.pos.trans_le (hg.box.2 false)
  norm_num
  field_simp
  constructor <;> intro H <;> linarith

end RenewableSelfRevision.Placement.Streams
