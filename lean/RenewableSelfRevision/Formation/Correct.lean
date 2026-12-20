import RenewableSelfRevision.Formation.Flags
import Mathlib.Analysis.InnerProductSpace.PiL2

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Sensitivity Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] (s : Supply) (Q : Law S A) (o : S)

/-- A proposed scalar Poisson solution identifies the corresponding
projection of the joint corrector including the endpoint term. -/
theorem recognized {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : S → A → E) (g : E →L[ℝ] ℝ) (v : S → ℝ)
    (h : ∀ i, ∑ a, Q.p i a * (g (Y i a) + v (Q.dest i a) - v i) = 0) :
    g (Q.center o (Q.row Y)) = 0 ∧
    ∀ i a, g (Q.correct o Y i a) = g (Y i a) + v (Q.dest i a) - v i := by
  let f := Q.row Y
  let w := fun i => v i - v o
  have he : Q.anchor o w = fun i => g (f i) := by
    funext i
    have hh := h i
    simp only [mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,Q.total,one_mul] at hh
    simp only [anchor_eq,w,avg,f,row,map_sum,map_smul,smul_eq_mul,mul_sub,sum_sub_distrib,
      ← sum_mul,Q.total,one_mul]
    linarith
  have hs : Q.solve o (fun i => g (f i)) = w := by rw [← he,solve_left]
  have hc : ∀ i, g (Q.liftSolve o f i) = w i := by
    intro i
    have hd : (fun j => g (f j)) = ∑ j, g (f j) • (point j : S → ℝ) := by
      funext j
      simp [sum_apply,point]
    rw [← hs,hd,map_sum,sum_apply,liftSolve,map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  constructor
  · have hh : g (Q.center o f) = Q.mean o (fun i => g (f i)) := by
      simp only [center,map_sum,map_smul,smul_eq_mul,mean_weight]
    rw [hh,mean_apply,hs]
    exact sub_self _
  intro i a
  change g (Y i a + Q.corrector o f (Q.dest i a) - Q.corrector o f i) = _
  rw [corrector,corrector,map_sub,map_add,map_sub,map_sub,hc,hc]
  unfold w
  ring

abbrev Plane := EuclideanSpace ℝ Bool
def bill (_ : Unit) : Plane →L[ℝ] ℝ := EuclideanSpace.proj false
def read : Plane →L[ℝ] ℝ := EuclideanSpace.proj true

variable (J : S → A → ℝ)

def netUse (_ : S) (x : Letter A) := flag x.1 - flag x.2.1
def event (fresh : Bool) (i : S) (x : Letter A) :=
  if x.1 then (if fresh then flag x.2.1 else 1) * J i x.2.2 else 0
def rate (fresh : Bool) := s.d * (if fresh then s.d else 1) * mean J o Q
def driver (fresh : Bool) (i : S) (x : Letter A) : Plane :=
  WithLp.toLp 2 (fun t => if t then event J fresh i x - s.rate Q o J fresh else netUse i x)
def gain (fresh : Bool) (i : S) := (if fresh then s.d else 1) * solution J o Q i

theorem bill_correct (fresh : Bool) :
    bill () ((s.period Q).center o ((s.period Q).row (s.driver Q o J fresh))) = 0 ∧
    ∀ i x, bill () ((s.period Q).correct o (s.driver Q o J fresh) i x) = netUse i x := by
  apply And.imp_right _ (recognized (s.period Q) o (s.driver Q o J fresh) (bill ())
    (fun _ => 0) ?_)
  · intro h i x
    simpa only [add_zero,sub_zero] using h i x
  intro i
  simp only [add_zero,sub_zero]
  change ∑ x, (s.period Q).p i x * netUse i x = 0
  rw [s.flag_sum]
  exact sum_eq_zero fun x _ => by simp [netUse,flag,mul_comm]

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] (s : Supply) (Q : Law S A) (o : S)
  (J : S → A → ℝ)

def shift (fresh : Bool) (i : S) (x : Letter A) :=
   event J fresh i x - s.rate Q o J fresh +
     s.gain Q o J fresh ((s.period Q).dest i x) - s.gain Q o J fresh i

theorem shift_avg (fresh : Bool) (i : S) :
    ∑ x, (s.period Q).p i x * s.shift Q o J fresh i x = 0 := by
  let c := s.d * (if fresh then s.d else 1)
  have he : ∑ a, Q.p i a * innovation J o Q i a = 0 := congrFun (innovation_row J o Q) i
  rw [s.flag_sum, ← mul_zero c, ← he,mul_sum]
  exact sum_congr rfl fun a _ => by
    cases fresh <;> simp only [c, shift,event,flag,rate,gain,period,innovation,ite_true,
      Bool.false_eq_true,if_false] <;> ring

theorem read_correct (fresh : Bool) :
    read ((s.period Q).center o ((s.period Q).row (s.driver Q o J fresh))) = 0 ∧
    ∀ i x, read ((s.period Q).correct o (s.driver Q o J fresh) i x) =
      s.shift Q o J fresh i x :=
  recognized (s.period Q) o (s.driver Q o J fresh) read (s.gain Q o J fresh)
    (s.shift_avg Q o J fresh)

theorem centered (fresh : Bool) :
    (s.period Q).center o ((s.period Q).row (s.driver Q o J fresh)) = 0 := by
  ext j
  cases j
  · exact (s.bill_correct Q o J fresh).1
  exact (s.read_correct Q o J fresh).1

end RenewableSelfRevision.Formation.Supply
