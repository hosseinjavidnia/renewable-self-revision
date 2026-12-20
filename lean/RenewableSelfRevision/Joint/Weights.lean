import RenewableSelfRevision.Joint.Strict
import RenewableSelfRevision.Perron.Tilt

/-! Local Perron normalization and the original physical measure of every
finite word, including failed support tests. All zero rows of the padded
alphabet are handled before projecting destinations. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology Real
open scoped Classical InnerProductSpace
variable {S A Z E V : Type*} [Fintype S] [Fintype A] [Nonempty S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law Z A) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → V) (t : V →L[ℝ] ℝ) (r : V)

def physical (i : Z) := M.weight (f i)
def biased := M.tilt (fun i a => t (J i a)) 1
def basePrice := log (biased M J t).eigen.root - t r
def logVector (i : Z) := log ((biased M J t).eigen.v (f i))

structure lift : Prop where
  rows : ∀ i a, Q.p i a = (biased M J t).eigen.q (f i) a
  destination : ∀ i a, 0 < Q.p i a → f (Q.dest i a) = M.dest (f i) a
  mark : ∀ i a, 0 < Q.p i a → P (Y i a) = J (f i) a - r

theorem single_edge (h : lift Q Y P M f J t r) (i : Z) (a : A) :
    M.p (f i) a = exp (basePrice M J t r - t (P (Y i a)) + logVector M f J t i -
      logVector M f J t (Q.dest i a)) * Q.p i a := by
  let e := (biased M J t).eigen
  have he : (biased M J t).p (f i) a = M.p (f i) a * exp (t (J (f i) a)) := by
    change M.p (f i) a * exp (1 * t (J (f i) a)) = _
    rw [one_mul]
  rcases (Q.nn i a).eq_or_lt with hz|hp
  · have hq : ¬0 < e.q (f i) a := by rw [← h.rows]; exact not_lt.mpr hz.ge
    rw [e.q_pos,he,mul_pos_iff_of_pos_right (exp_pos _)] at hq
    rw [← hz,mul_zero]
    exact le_antisymm (le_of_not_gt hq) (M.nn _ _)
  · rw [h.mark i a hp,basePrice,logVector,logVector,h.destination i a hp,map_sub,
      sub_sub_eq_add_sub,sub_add_cancel,h.rows,Perron.Block.Eigen.q,he]
    change _ = exp (log e.root - t (J (f i) a) + log (e.v (f i)) -
      log (e.v (M.dest (f i) a))) * (_ * e.v (M.dest (f i) a) / (e.root*e.v (f i)))
    rw [exp_sub,exp_add,exp_sub,exp_log e.pos,exp_log (e.positive _),exp_log (e.positive _)]
    have h1 := e.pos
    have h2 := e.positive (f i)
    have h3 := e.positive (M.dest (f i) a)
    field_simp

theorem path_weight (h : lift Q Y P M f J t r) (i : Z) (w : List A) :
    physical M f i w = exp (w.length * basePrice M J t r - t (P (Q.accumulated Y i w)) +
      logVector M f J t i - logVector M f J t (Q.last i w)) * Q.weightPath i w := by
  induction w generalizing i with
  | nil => simp [physical,Perron.Block.weight,accumulated,last,weightPath]
  | cons a w ih =>
    rw [physical,Perron.Block.weight,single_edge Q Y P M f J t r h,weightPath]
    rcases (Q.nn i a).eq_or_lt with he|ha
    · simp [← he]
    rw [← h.destination i a ha,← physical,ih,List.length_cons,Nat.cast_succ,last,accumulated,
      map_add,map_add,mul_mul_mul_comm,← exp_add]
    congr 2
    ring

end RenewableSelfRevision.Joint
