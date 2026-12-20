import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! S12.1–4, H03. Single realized prefixes, indexed by the observer.
The signed measured continuous contribution need not be of bounded variation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore

structure Account where
  start : ℝ
  pulses : ℝ
  exchange : ℝ
  running : ℝ
  repair : ℝ
  assembly : ℝ
  revision : ℝ
  modelling : ℝ
  loss : ℝ
  spill : ℝ
  remaining : ℝ

namespace Account
variable (p : Account)

def other := p.running + p.repair + p.assembly + p.modelling + p.loss + p.spill
def balance := p.remaining = p.start + p.pulses + p.exchange - p.revision - p.other

/-- Include intermediate readings in I whenever either side of an impulse has a guard. -/
def accepted {I : Type*} (q : I → Account) (cap : ℝ) :=
  ∀ i, (q i).balance ∧ (q i).remaining ∈ Set.Icc (0:ℝ) cap

theorem finiteBudget {n : ℕ} {u r floor : ℝ} (hr : 0 < r)
    (hb : p.balance) (hO : 0 ≤ p.other) (hR : n * r ≤ p.revision)
    (hU : p.pulses + p.exchange ≤ u) (hf : floor ≤ p.remaining) :
    n ≤ ⌊(p.start + u - floor) / r⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hr]
  unfold balance at hb
  linarith

end Account

/-- Gross restoration and spill are kept separately. -/
structure Stock where
  start : ℝ
  restored : ℝ
  retired : ℝ
  disabled : ℝ
  spill : ℝ
  remaining : ℝ
  balance : remaining = start + restored - retired - disabled - spill
  nn : 0 ≤ remaining
  decay : 0 ≤ disabled
  overflow : 0 ≤ spill

theorem Stock.bound (p : Stock) {n : ℕ} {r b : ℝ} (hr : 0 < r)
    (hR : n * r ≤ p.retired) (hB : p.restored - p.spill ≤ b) :
    n ≤ ⌊(p.start + b) / r⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hr]
  linarith [p.balance, p.nn, p.decay]

theorem Stock.depletion (p : Stock) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hR : n * r ≤ p.retired) (hb : p.restored = 0) :
    n ≤ ⌊p.start / r⌋₊ := by
  simpa using p.bound hr hR (b:=0) (by linarith [p.overflow])

theorem Stock.needRestoration (p : Stock) {n : ℕ} {r : ℝ}
    (hR : n * r ≤ p.retired) (hc : p.start ≤ p.remaining) :
    n * r + p.disabled ≤ p.restored - p.spill := by
  linarith [p.balance]

/-- A uniform decrement is needed even if each separate event has positive cost. -/
theorem smallerLoss (n : ℕ) :
    0 < (1/2:ℝ)^(n+1) ∧ (1/2:ℝ)^(n+1) < (1/2:ℝ)^n := by
  have hp : (0:ℝ) < (1/2:ℝ)^n := by positivity
  rw [pow_succ]
  constructor <;> linarith

theorem netLoss {e : ℕ → ℝ} {n : ℕ} {ε floor : ℝ} (hε : 0 < ε)
    (dec : ∀ i < n, e (i+1) ≤ e i - ε) (hf : floor ≤ e n) :
    n ≤ ⌊(e 0 - floor)/ε⌋₊ := by
  have h : e n ≤ e 0 - n*ε := by
    clear hf
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := ih (fun i hi => dec i (Nat.lt_succ_of_lt hi))
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [dec n (Nat.lt_succ_self _)]
  apply Nat.le_floor
  rw [le_div_iff₀ hε]
  linarith

/-- One measured matched pair. The two survival probabilities refer to
the unclamped, trigger-free trial. The generator test uses the clamps. -/
structure Assay (G : Type*) where
  available : Prop
  left : G
  right : G
  leftStill : ℝ
  rightStill : ℝ
  leftMoves : ℝ
  rightMoves : ℝ

def Assay.tests {G : Type*} (d : Assay G) (ε : ℝ) :=
  d.available ∧ d.left ≠ d.right ∧ 1-ε ≤ d.leftStill ∧ 1-ε ≤ d.rightStill ∧
  (ε < d.leftMoves ∨ ε < d.rightMoves)

def Assay.transport {G H : Type*} (d : Assay G) (e : G ≃ H) : Assay H :=
  ⟨d.available,e d.left,e d.right,d.leftStill,d.rightStill,d.leftMoves,d.rightMoves⟩

theorem Assay.rename {G H : Type*} (d : Assay G) (e : G ≃ H) (ε : ℝ) :
    (d.transport e).tests ε ↔ d.tests ε := by
  simp [transport,tests]

end RenewableSelfRevision.HistoricalCore
