import RenewableSelfRevision.Triangle.Rules
import RenewableSelfRevision.Paired.Offers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For rules A and B the difference between projected and observed shortfall
is a terminal stock correction. The bounds here use the population weights.
They apply path by path, before any averaging over surviving histories.
-/

noncomputable section
namespace RenewableSelfRevision.Paired

open Triangle

/-- Count revisions, including a rejected right deposit in rule B. -/
def fourCount (second : Bool) (w : List Act) : ℝ := (w.map (fourRevision second)).sum

def fourShortfall (second : Bool) (B : ℕ) (w : List Act) : ℝ :=
  B * (1/2 - fourCount second w / w.length)

/-- The input state consists of deficits from full stock. -/
def fourSpill (s : State) (a : Act) : ℕ × ℕ :=
  match a with
  | .addL => (spill s a, 0)
  | .addR => (0, spill s a)
  | _ => (0, 0)

def fourRejected (s : State) : List Act → ℕ × ℕ
  | [] => (0, 0)
  | a :: w => fourSpill s a + fourRejected (step s a) w

def fourProjection (second : Bool) (B : ℕ) (w : List Act) : ℝ :=
  let u := fourRejected full w
  (B : ℝ) / w.length * project (fourWeights second) (u.1, u.2)

/-- A uses the sum of the two coordinates, B the left minus the right. -/
def signedPair (second : Bool) (v : ℕ × ℕ) : ℤ :=
  if second then (v.1 : ℤ) - v.2 else (v.1 : ℤ) + v.2

private theorem four_step_balance (second : Bool) (s : State) (a : Act) :
    signedPair second (step s a) =
      signedPair second s + mark second a + signedPair second (fourSpill s a) := by
  cases a <;> cases second <;> simp [step, signedPair, mark, fourSpill, spill] <;>
    (try split_ifs) <;> omega

/-- Conservation for both choices of sign and any initial stocks. -/
theorem four_signed_balance (second : Bool) (s : State) (w : List Act) :
    sumH second w = signedPair second (finish s w) - signedPair second s -
      signedPair second (fourRejected s w) := by
  induction w generalizing s with
  | nil => simp [sumH, finish, fourRejected, signedPair]
  | cons a w ih =>
    rw [sumH_cons, finish, fourRejected, ih (step s a), four_step_balance]
    cases second <;> simp [signedPair] <;> ring

theorem four_count_centered (second : Bool) (w : List Act) :
    2 * fourCount second w - w.length = (sumH second w : ℝ) := by
  induction w with
  | nil => simp [fourCount, sumH]
  | cons a w ih =>
    rw [sumH_cons, Int.cast_add, ← ih]
    simp only [fourCount, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, fourRevision]
    ring

/-- The accounting identities for histories starting at full stocks.
Here x and y are final stocks, and u counts rejected deposits separately by store. -/
theorem four_stock_identities {B : ℕ} {w : List Act} (h : survives B full w) :
    let x := B - (finish full w).1
    let y := B - (finish full w).2
    let u := fourRejected full w
    2 * fourCount false w - w.length = 2 * (B : ℝ) - x - y - u.1 - u.2 ∧
    2 * fourCount true w - w.length = (y : ℝ) - x - u.1 + u.2 := by
  have ht := terminal_valid h
  unfold Valid at ht
  dsimp only
  rw [four_count_centered, four_count_centered, four_signed_balance false full w,
    four_signed_balance true full w]
  simp only [Nat.cast_sub (show (finish full w).1 ≤ B by omega),
    Nat.cast_sub (show (finish full w).2 ≤ B by omega)]
  simp [signedPair, full]
  constructor <;> ring

/-- At full initial stocks the only discrepancy is the signed terminal deficit. -/
theorem four_gap (second : Bool) (B : ℕ) {w : List Act} (hw : 0 < w.length) :
    fourProjection second B w - fourShortfall second B w =
      (B : ℝ) * (signedPair second (finish full w) : ℝ) / (2 * w.length) := by
  have hs := four_count_centered second w
  rw [four_signed_balance second full w] at hs
  have hn : (w.length : ℝ) ≠ 0 := by positivity
  have hp : (2 : ℝ) * project (fourWeights second)
      ((fourRejected full w).1, (fourRejected full w).2) =
      (signedPair second (fourRejected full w) : ℝ) := by
    cases second <;> simp [fourWeights, project, signedPair] <;> ring
  have hz : signedPair second full = 0 := by cases second <;> rfl
  rw [hz, sub_zero, Int.cast_sub, ← hp] at hs
  unfold fourProjection fourShortfall
  dsimp only
  field_simp
  congr 1
  linarith

theorem four_gap_bound (second : Bool) {B : ℕ} {w : List Act}
    (h : survives B full w) (hw : 0 < w.length) :
    |fourProjection second B w - fourShortfall second B w| ≤
      (B : ℝ)^2 / (2 * w.length) := by
  have ht := terminal_valid h
  unfold Valid at ht
  have hs : |signedPair second (finish full w)| ≤ (B : ℤ) := by
    rw [abs_le]
    cases second <;> simp [signedPair] <;> omega
  have hr : |(signedPair second (finish full w) : ℝ)| ≤ (B : ℝ) := by
    exact_mod_cast hs
  rw [four_gap second B hw, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (w.length : ℝ)),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)), sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)

/-- At the longest horizon accounting alone puts the population-weight gap
inside the experiment's tolerance of 0.01 for every surviving word. -/
theorem four_long_horizon (second : Bool) {B : ℕ} {w : List Act}
    (h : survives B full w) (hb : 0 < B) (hn : w.length = 128 * B^2) :
    |fourProjection second B w - fourShortfall second B w| < 1/100 := by
  calc
    _ ≤ (B : ℝ)^2 / (2 * w.length) := four_gap_bound second h (by rw [hn]; positivity)
    _ = 1/256 := by
      rw [hn]
      push_cast
      field_simp
      ring
    _ < 1/100 := by norm_num

end RenewableSelfRevision.Paired
