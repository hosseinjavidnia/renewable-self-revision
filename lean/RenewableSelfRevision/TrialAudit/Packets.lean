import RenewableSelfRevision.TrialAudit.Missing
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

namespace Net
variable {S : Type} {g : Net S} {x y : State S} {u : List (Op S)}
def expenses (g : Net S) (f : State S → Op S → ℝ) : State S → List (Op S) → ℝ
  | _,[] => 0
  | x,i::u => f x i + expenses g f (g.move x i) u

theorem paid (hp : Path g x u y) (f : State S → Op S → ℝ) :
    (stock y : ℝ) + expenses g (fun z i => (f z i-1)*input i + g.loss i) x u =
    stock x + expenses g (fun z i => f z i*input i) x u := by
  induction hp with
  | endAt => simp [expenses]
  | @next x y i v hi hv ih =>
    have he := g.balance x i hi
    have hc : (stock (g.move x i) : ℝ) + g.loss i = stock x + input i := by exact_mod_cast he
    simp only [expenses]
    linarith only [hc,ih]

theorem discarded (f : State S → Op S → ℝ) (hf : ∀ z i, 1 ≤ f z i) :
    0 ≤ expenses g (fun z i => (f z i-1)*input i + g.loss i) x u := by
  induction u generalizing x with
  | nil => exact le_rfl
  | cons i u ih =>
    rw [expenses]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (hf x i)) (by positivity))
      (by positivity)) ih
end Net
end RenewableSelfRevision.TrialAudit
