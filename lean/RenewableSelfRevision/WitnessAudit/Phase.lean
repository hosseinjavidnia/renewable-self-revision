import RenewableSelfRevision.Predictor.Poisson
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Reflection

noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open scoped Fin.CommRing Fin.NatCast
open Finset Real Predictor

abbrev Phase := Fin 6
def mode : Phase → ℕ := ![0,1,1,1,0,0]
def route : Phase → ℕ := ![0,0,1,1,1,0]
def work : Phase → ℕ := ![2,2,1,2,2,1]
def reviser : Phase → ℕ := ![1,1,0,1,1,0]
def upkeep : Phase → ℕ := ![1,1,0,1,1,0]

def change (i : Phase) : ℕ := if route (i+1) = route i then 0 else 1
def refill (i : Phase) : ℕ := if work i < work (i+1) then 1 else 0
def shift (i : Phase) : ℕ := if mode i = mode (i+1) then 0 else 1
def waste (i : Phase) : ℕ := 3 * change i + refill i
def meter (i : Phase) : ℕ := work i + reviser i + upkeep i
abbrev ready (i : Phase) := reviser i = 1 ∧ upkeep i = 1 ∧ 2 ≤ work i

theorem physical : ∀ i : Phase,
    0 < work i ∧ shift i + change i + refill i = 1 ∧
    (change i = 1 → ready i ∧ mode i ≠ route i ∧ mode (i+1) = route (i+1) ∧
      ¬ready (i+1) ∧ refill (i+1) = 1) ∧
    (refill i = 1 → mode i = route i ∧ route (i+1) = route i ∧ ready (i+1)) ∧
    (shift i = 1 → mode i = route i ∧ ready i ∧ ready (i+1) ∧ change (i+1) = 1) ∧
    work (i+1) + change i = work i + refill i ∧
    reviser (i+1) + change i = reviser i + refill i ∧
    upkeep (i+1) + change i = upkeep i + refill i ∧
    meter (i+1) + waste i = meter i + 4*refill i := by
  intro i
  fin_cases i <;> decide

def count (f : Phase → ℕ) (i : Phase) (n : ℕ) := ∑ k ∈ range n, f (i + (k:Phase))

theorem balance (i : Phase) (n : ℕ) :
    meter (i+(n:Phase)) + count waste i n = meter i + 4 * count refill i n ∧
    work (i+(n:Phase)) + count change i n + 2 * count refill i n =
      work i + 3 * count refill i n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := (physical (i+(n:Phase))).2.2.2.2.2
    unfold count at ih ⊢
    rw [Nat.cast_succ,←add_assoc]
    simp only [sum_range_succ]
    omega

theorem six (i : Phase) :
    i + 6 = i ∧ count change i 6 = 2 ∧ count refill i 6 = 2 ∧ count waste i 6 = 8 := by
  fin_cases i <;> decide

theorem uniform (f : Phase → ℝ) (k : ℕ) :
    ∑ i : Phase, f (i+(k:Phase)) = ∑ i : Phase, f i :=
  Equiv.sum_comp (Equiv.addRight (k:Phase)) f

theorem average (v : ℝ) :
    (∑ i : Phase, (change i:ℝ) * v / 6) = v/3 ∧
    (∑ i : Phase, (refill i:ℝ) * v / 6) = v/3 := by
  have hc : ∑ i : Phase, change i = 2 := by decide
  have hr : ∑ i : Phase, refill i = 2 := by decide
  simp only [← sum_div,← sum_mul,← Nat.cast_sum,hc,hr]
  norm_num
  ring

end RenewableSelfRevision.WitnessAudit
