import RenewableSelfRevision.Placement.TriangleMode
import RenewableSelfRevision.TriangleAudit.Ledger
import RenewableSelfRevision.Spectrum.Theorem

/-! The four actual transactions and two alternative physical marks,
represented by the one-mode operating law. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Tri
open Energy TraceFace Real Triangle Triangle.Act Markov Coefficient Filter Topology
open scoped Classical RealInnerProductSpace

def actions : Fintype Act := ⟨alphabet,mem_letters⟩
attribute [local instance] actions
abbrev E := EuclideanSpace ℝ Bool

theorem four {H : Type*} [AddCommMonoid H] (f : Act → H) :
    (∑ a, f a) = f takeL + f takeR + f addL + f addR := by
  change (∑ a ∈ alphabet, f a) = _
  simp [alphabet,add_assoc]

def law : Law Unit Act where
  dest _ _ := ()
  p _ _ := 1/4
  nn _ _ := by norm_num
  total _ := by rw [four]; norm_num
  reach i j := by cases i; cases j; exact Relation.ReflTransGen.refl

def use : Act → Bool → ℝ
  | takeL => fun i => if i then 1 else 0
  | takeR => fun i => if i then 0 else 1
  | addL => fun i => if i then -1 else 0
  | addR => fun i => if i then 0 else -1

def driver (_ : Unit) (a : Act) : E := WithLp.toLp 2 (use a)
def read (i : Bool) : E →L[ℝ] ℝ := EuclideanSpace.proj i
def markMap (d : Bool) : E →L[ℝ] ℝ :=
  (1/2:ℝ) • (read true + (if d then -read false else read false))

theorem mark_eval (d : Bool) (a : Act) :
    markMap d (driver () a) = (change d a:ℝ) - 1/2 := by
  cases a <;> cases d <;> norm_num [markMap,read,driver,use,change]

theorem transfer (d : Bool) (r : Bool × Bool) (w : List Act) :
    ((w.map fun a => markMap d (driver () a)).sum : ℝ) =
      (TriangleAudit.switches d r w:ℝ) - w.length / 2 := by
  rw [TriangleAudit.counted_switches]
  induction w with
  | nil => simp [changes]
  | cons a w ih =>
    simp only [changes,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,mark_eval] at ih ⊢
    rw [ih]
    ring

theorem weight : law.weight () () = 1 := by simpa using law.weight_sum ()

theorem centered : law.center () (law.row driver) = 0 := by
  rw [Markov.Law.center,Fintype.sum_unique]
  change law.weight () () • law.row driver () = _
  rw [weight,one_smul,Markov.Law.row,four]
  ext i
  cases i <;> norm_num [law,driver,use]

theorem cov (g h : E →L[ℝ] ℝ) :
    Joint.covariance law () driver g h =
      ∑ a, 1/4 * (g (driver () a) * h (driver () a)) := by
  rw [Joint.covariance_eval,Fintype.sum_unique]
  change law.weight () () * _ = _
  rw [weight,one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : law.correct () driver () a = driver () a := add_sub_cancel_right _ _
  rw [he]
  rfl

theorem variances : Trace.variance law () driver read = variance := by
  funext i
  rw [Trace.variance,cov,four]
  cases i <;> norm_num [driver,read,use,variance]

theorem independent : Trace.Independent law () driver read := by
  refine ⟨fun i => by rw [variances]; unfold variance; norm_num,?_⟩
  intro i j h
  rw [cov,four]
  cases i <;> cases j <;> first | contradiction | norm_num [read,driver,use]

theorem price_eval (d : Bool) (z : ℝ) (a : Act) :
    priceMap (markMap d) z (driver () a) = ((change d a:ℝ) - 1/2) * z := by
  change ⟪z,markMap d (driver () a)⟫ = _
  rw [mark_eval]
  rfl

theorem cross (d : Bool) (z : ℝ) (i : Bool) :
    Joint.cross law () driver read (markMap d) z i =
      if i then z/4 else if d then -z/4 else z/4 := by
  rw [Joint.cross,cov,four]
  simp only [price_eval]
  cases i <;> cases d <;> norm_num [change,read,driver,use] <;> ring

theorem mark_variance (d : Bool) (z : ℝ) :
    Joint.markVariance law () driver (markMap d) z = z^2/4 := by
  rw [Joint.markVariance,cov,four]
  simp only [price_eval]
  cases d <;> norm_num [change] <;> ring

end RenewableSelfRevision.Placement.Tri
