import RenewableSelfRevision.HistoricalBelief.Decision

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open Predictor Finset
open scoped Matrix Classical

abbrev Belief (S : Type*) [Fintype S] := {b : S → ℝ // Law b}

structure Camera (S A O : Type*) [Fintype S] [Fintype O] where
  K : A → O → Matrix S S ℝ
  pos : ∀ a o i j,0 ≤ K a o i j
  sub : ∀ a i,∑ o,∑ j,K a o i j ≤ 1

namespace Camera
variable {S A O : Type*} [Fintype S] [Fintype O] (D : Camera S A O)

theorem slice (a : A) (o : O) : Subkernel (D.K a o) :=
  ⟨D.pos _ _,fun i => (single_le_sum (f:=fun y => ∑ j,D.K a y i j)
    (fun _ _ => sum_nonneg fun _ _ => D.pos _ _ _ _) (mem_univ o)).trans (D.sub a i)⟩

def mass (b : Belief S) (a : A) (o : O) : ℝ := alive b.val (D.K a o)

theorem total (b : Belief S) (a : A) : ∑ o,D.mass b a o ≤ 1 := by
  simp only [mass,alive_eq,payoff,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
  rw [sum_comm]
  apply le_trans _ b.property.sum.le
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (b.property.nn i) (D.sub a i)

theorem measure (a : A) (o : O) : Measurable (fun b => D.mass b a o) := by
  simp only [mass,alive,Matrix.vecMul,dotProduct]
  exact Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).mul_const _

def post (b : Belief S) (a : A) (o : O) : Belief S :=
  if h : 0 < D.mass b a o then ⟨posterior b.val (D.K a o),
    posterior_law b.property (D.slice a o) h⟩ else b

theorem filter (a : A) (o : O) : Measurable (fun b => D.post b a o) := by
  have h : Measurable (fun b => (D.post b a o).val) := by
    have hh : (fun b => (D.post b a o).val) =
        (fun b => if 0 < D.mass b a o then
          posterior b.val (D.K a o) else b.val) := by
      funext b
      unfold post
      split <;> rfl
    rw [hh]
    apply Measurable.ite (measurableSet_lt measurable_const (D.measure a o))
      _ measurable_subtype_coe
    apply measurable_pi_lambda
    intro j
    apply Measurable.div _ (D.measure a o)
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_subtype_coe).mul_const _
  exact h.subtype_mk

theorem normalize (b : Belief S) (a : A) (o : O) (j : S) :
    D.mass b a o * (D.post b a o).val j = (b.val ᵥ* D.K a o) j := by
  rw [post]
  split
  · next h => exact bayes h j
  next h =>
    have hz : D.mass b a o = 0 := le_antisymm (not_lt.mp h) (alive_range b.property (D.slice a o)).1
    rw [hz,zero_mul,no_mass b.property (D.slice a o) h,Pi.zero_apply]

def problem : Process (Belief S) A O where
  p := D.mass
  next := D.post
  nonneg b a o := (alive_range b.property (D.slice a o)).1
  total := D.total
  prob := D.measure
  update := D.filter

/-- Bayes law at every reachable observation history, with exact zero
unnormalized row also on an unsupported record. -/
def stream (b : Belief S) : List (A × O) → Belief S
  | [] => b
  | (a,o)::t => D.post (stream b t) a o

def weight (b : Belief S) : List (A × O) → ℝ
  | [] => 1
  | (a,o)::t => weight b t * D.mass (D.stream b t) a o

def joint (b : Belief S) : List (A × O) → S → ℝ
  | [] => b.val
  | (a,o)::t => joint b t ᵥ* D.K a o

theorem forward (b : Belief S) (w : List (A × O)) :
    D.joint b w = D.weight b w • (D.stream b w).val := by
  induction w with
  | nil => simp [joint,weight,stream]
  | cons h t ih =>
    obtain ⟨a,o⟩ := h
    rw [joint,ih,weight,stream,Matrix.smul_vecMul]
    ext i
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,D.normalize]

end Camera
end RenewableSelfRevision.HistoricalBelief
