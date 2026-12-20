import RenewableSelfRevision.Commit.Action
import RenewableSelfRevision.Commit.Rack
import RenewableSelfRevision.Commit.Synchronize
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

def folders (D : Instruments) (n : ℕ) :
    Records D n ≃ (Data D.axis n × Data D.focus n × Data D.challenge n) :=
  ⟨fun x => (x.j,x.v,x.u),fun y => ⟨y.1,y.2.1,y.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance (D : Instruments) (n : ℕ) : Fintype (Records D n) :=
  Fintype.ofEquiv _ (folders D n).symm

def encode (D : Instruments) (n : ℕ) := Fintype.equivFin (Records D n)

def table (D : Instruments) (n : ℕ) (R : Design)
    (u : Fin (Fintype.card (Records D n))) :=
  let y := observe R ((encode D n).symm u)
  (y,select R y,proposal R y,control R y)

theorem exact_table (R : Design) (x : Records D n) :
    let y := observe R x
    table D n R (encode D n x) = (y,select R y,proposal R y,control R y) := by
  simp [table]

def wide (q : ℚ) := q.num.natAbs + q.den + 2
def width (R : Design) (x : Records D n) :=
  let y := observe R x
  (∑ i,wide (y.j i)) + (∑ i,wide (y.v i)) + (∑ i,wide (y.u i)) +
    wide (proposal R y).1 + wide (proposal R y).2 + wide (control R y).1 +
    wide (control R y).2 + 5

def size (D : Instruments) (n : ℕ) (R : Design) :=
  27*n + (∑ x : Records D n, (width R x + 1))

theorem enough (R : Design) (x : Records D n) :
    27*n + width R x + 1 ≤ size D n R := by
  unfold size
  rw [add_assoc]
  exact Nat.add_le_add_left (Finset.single_le_sum (f:=fun a : Records D n => width R a + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) _

theorem all_laws {I : Type} [Fintype I] (E : I → Device) (n : ℕ)
    [f : Fintype (Data E n)] : @Law (Data E n) f (chance E) := by
  convert normalized E n using 1

theorem law (D : Instruments) (n : ℕ) : Law (volume (D:=D) (n:=n)) := by
  refine ⟨fun x => mul_nonneg (mul_nonneg ((all_laws D.axis n).nn x.j)
    ((all_laws D.focus n).nn x.v)) ((all_laws D.challenge n).nn x.u),?_⟩
  let f := fun y : Data D.axis n × Data D.focus n × Data D.challenge n =>
    chance D.axis y.1 * (chance D.focus y.2.1 * chance D.challenge y.2.2)
  rw [show (volume (D:=D) (n:=n)) = fun x => f (folders D n x) by
        funext x;exact mul_assoc ..,Equiv.sum_comp]
  simp only [f,Fintype.sum_prod_type,←Finset.mul_sum,(all_laws D.challenge n).sum,(all_laws D.focus n).sum,(all_laws D.axis n).sum,mul_one]

def bill (D : Instruments) (n : ℕ) (R : Design) :=
  27*n*2010 + 2*size D n R + 1

theorem financed (D : Instruments) (n : ℕ) (R : Design) (c : Bool) :
    let N := bill D n R
    let m := 8*N
    27*n*2010 + 2*size D n R < N ∧
    (Line.cap m).memory = m ∧
    Chamber.Steps (Line.cap m) Line.feeTable (Line.reserve m (Line.startCell c))
      (((Line.staged c N) ++ Line.expand (Line.startCell c) (Line.ready c)).map (Line.liftStep m))
      (Line.reserve m (Line.settled (!c))) ∧
    Chamber.tally Chamber.takes (Line.staged c N) = 3*N ∧
    Chamber.tally (Chamber.billed Line.feeTable .learn) (Line.staged c N) = N :=
  ⟨Nat.lt_succ_self _,rfl,Line.available _ _ _,(Line.stages _ _).2⟩

end Integrated
end RenewableSelfRevision.Commit
