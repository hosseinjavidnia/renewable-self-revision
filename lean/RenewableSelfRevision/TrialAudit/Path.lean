import RenewableSelfRevision.TrialAudit.Bits
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open Finset
namespace Net
variable {S : Type} {g : Net S} {x y z : State S} {u v : List (Op S)}

inductive Path (g : Net S) : State S → List (Op S) → State S → Prop
  | endAt {x} : Path g x [] x
  | next {x y i u} : g.fires x i → Path g (g.move x i) u y → Path g x (i::u) y

theorem Path.append (h : Path g x u y) (k : Path g y v z) : Path g x (u++v) z := by
  induction h with
  | endAt => exact k
  | next he _ ih => exact .next he (ih k)

def amount (f : Op S → ℕ) (u : List (Op S)) := (u.map f).sum
theorem amount_add (f : Op S → ℕ) (u v : List (Op S)) :
    amount f (u++v) = amount f u + amount f v := by simp [amount]

def accept (F : Op S → ℕ) (i : Op S) := F i * input i
def waste (g : Net S) (F : Op S → ℕ) (i : Op S) := (F i-1) * input i + g.loss i
theorem Path.ledger (h : Path g x u y) (F : Op S → ℕ) (hf : ∀ i, 1 ≤ F i) :
    stock y + amount (g.waste F) u = stock x + amount (accept F) u := by
  induction h with
  | endAt => rfl
  | @next x y i u hi _ ih =>
    have he := g.balance x i hi
    have hh := congrArg (fun z => z * input i) (Nat.sub_add_cancel (hf i))
    simp only [Nat.add_mul,one_mul] at hh
    simp only [amount,List.map_cons,List.sum_cons,waste,accept] at ih ⊢
    omega

def toll (r : State S → Op S → ℝ) (b : State S → ℝ) (g : Net S) :
    State S → List (Op S) → ℝ
  | _,[] => 1
  | a,i::w => r a i / b a * toll r b g (g.move a i) w

theorem Path.probability (h : Path g x u y)
    {r : State S → Op S → ℝ} {b : State S → ℝ}
    (hi : ∀ a i, g.fires a i → 0 < r a i ∧ r a i ≤ b a) :
    0 < toll r b g x u := by
  induction h with
  | endAt => exact one_pos
  | next he _ ih =>
    obtain ⟨hl,hu⟩ := hi _ _ he
    exact mul_pos (div_pos hl (hl.trans_le hu)) ih

theorem Path.passive (h : Path g x u y) (hx : x.live = ∅) (hu : x.unused = false) :
    y.live = ∅ ∧ y.unused = false := by
  induction h with
  | endAt => exact ⟨hx,hu⟩
  | next he _ ih => exact ih (g.empty _ _ hu hx he).2 (g.empty _ _ hu hx he).1

end Net
end RenewableSelfRevision.TrialAudit
