import RenewableSelfRevision.Chamber.Rates
import RenewableSelfRevision.Counting.Theorem

/-! Raise the event table to a killed generator. Attach a paid finite
phase to unresolved states, and classify the first arrival into a
terminal record or loss. Parallel and silent channels are allowed. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}

namespace Resolve
open Finset Matrix Counting Predictor
open scoped Matrix.Norms.Operator

variable {X S U : Type*} [Fintype X] [Fintype S] [Fintype U]
  (rates : X → U → ℝ) (dest : X → U → Option (X ⊕ S))

def mass (x : X) (v : X ⊕ S) :=
  ∑ e, if dest x e = some v then rates x e else 0

def total (x : X) := ∑ e, rates x e

def live : Matrix X X ℝ :=
  of fun x y => mass rates dest x (.inl y) - if x = y then total rates x else 0

def done : Matrix X S ℝ :=
  of fun x y => mass rates dest x (.inr y)

def lost (x : X) := ∑ e, if dest x e = none then rates x e else 0

theorem consumed (x : X) :
    ∑ y, live rates dest x y + ∑ y, done rates dest x y = -lost rates dest x := by
  have he : ∑ v, mass rates dest x v + lost rates dest x = total rates x := by
    unfold mass lost total
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases hd : dest x e with
    | none => simp
    | some v => simp
  rw [Fintype.sum_sum_type] at he
  simp only [live,done,of_apply,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  linarith

theorem well_formed (h : ∀ i e, 0 ≤ rates i e) :
    Arrival (live rates dest) (done rates dest) := by
  have hn (i v) : 0 ≤ mass rates dest i v := by
    apply sum_nonneg
    intro e _
    split <;> simp [h]
  constructor
  · intro i j hij
    simpa [live,hij] using hn i (.inl j)
  · exact fun i j => hn i (.inr j)
  intro x
  rw [consumed,neg_nonpos]
  apply sum_nonneg
  intro e _
  split <;> simp [h]

omit [Fintype X] [Fintype S] in
theorem dominates {a : ℝ} (h : ∀ i e, 0 ≤ rates i e)
    (hu : ∀ i, total rates i ≤ a) (x : X) : -live rates dest x x ≤ a := by
  have hn : 0 ≤ mass rates dest x (.inl x) := by
    apply sum_nonneg
    intro e _
    split <;> simp [h]
  simp only [live,of_apply,if_true]
  linarith [hu x]

omit [Fintype X] [Fintype S] in
theorem tick {a : ℝ} (x y : X) :
    Predictor.Step (live rates dest) a x y = (if x = y then 1 - a⁻¹ * total rates x else 0) +
      a⁻¹ * mass rates dest x (.inl y) := by
  simp only [Predictor.Step, Matrix.add_apply,Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul,live,of_apply]
  split <;> ring

end Resolve

end RenewableSelfRevision.Chamber
