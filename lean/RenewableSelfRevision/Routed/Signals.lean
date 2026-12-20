import RenewableSelfRevision.Joint.Current
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The exact max-norm current and the joint use/current observation of a
finite labelled edge. The current may be empty or linearly redundant. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Filter Topology Real
open scoped Classical InnerProductSpace
variable {S A ι m : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype m]

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι
abbrev JointVec (ι m : Type*) := Vec (ι ⊕ m)

def currentSize (v : Vec m) := ‖(EuclideanSpace.equiv m ℝ) v‖

theorem max_gauge : ∃ K : ℝ, Gauge (currentSize (m := m)) K := by
  let f := (EuclideanSpace.equiv m ℝ).symm.toContinuousLinearMap
  refine ⟨‖f‖+1,by positivity,fun v => ?_,fun v => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => PiLp.norm_apply_le v j
  · refine le_trans (b := ‖f‖*currentSize v) ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    simpa [f,currentSize] using f.le_opNorm ((EuclideanSpace.equiv m ℝ) v)

def resource (m : Type*) [Fintype m] (j : ι) : JointVec ι m →L[ℝ] ℝ :=
  EuclideanSpace.proj (.inl j)

def signal (ι m : Type*) [Fintype ι] [Fintype m] : JointVec ι m →L[ℝ] Vec m :=
  (EuclideanSpace.equiv m ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (.inr j))

variable (Q : Law S A) (o : S) (R : ι → S → A → List ℝ)
  (J : S → A → Vec m) (r : Vec m)

def sample (i : S) (a : A) : JointVec ι m :=
  WithLp.toLp 2 (Sum.elim (fun j => net (R j) i a) (fun j => (J i a - r) j))

omit [Fintype S] [Fintype A] in
theorem sample_use (j : ι) (i : S) (a : A) :
    net (R j) i a = resource m j (sample R J r i a) := rfl

omit [Fintype S] [Fintype A] in
theorem sample_mark (i : S) (a : A) : signal ι m (sample R J r i a) = J i a - r := rfl

theorem read_center {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Y : S → A → E) (f : E →L[ℝ] V) :
    f (Q.center o (Q.row Y)) = Q.center o (Q.row (fun i a => f (Y i a))) := by
  simp only [center,row,map_sum,map_smul]

theorem center_mark (h : Q.center o (Q.row J) = r) :
    Q.center o (Q.row (fun i a => J i a - r)) = 0 := by
  simp only [center,row,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
    Q.total,Q.weight_sum,one_smul]
  exact sub_eq_zero.mpr h

theorem sample_center (h : Q.center o (Q.row J) = r)
    (hu : ∀ j, Q.center o (Q.row (net (R j))) = 0) :
    Q.center o (Q.row (sample R J r)) = 0 := by
  ext j
  cases j with
  | inl j =>
    change resource m j (Q.center o (Q.row (sample R J r))) = (0:ℝ)
    rw [read_center]
    exact hu j
  | inr j =>
    have he := read_center Q o (sample R J r) (signal ι m)
    simp only [sample_mark,center_mark Q o J r h] at he
    exact congrArg (fun v : Vec m => v j) he

end RenewableSelfRevision.Routed
