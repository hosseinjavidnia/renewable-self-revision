import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace RenewableSelfRevision.Report
set_option exponentiation.threshold 10000

inductive Device | C | X deriving DecidableEq
inductive Plan | reference | retained deriving DecidableEq
open Device Plan

def K : ℕ := 10^480
def T : ℕ := 10^27
def R : ℕ := 2*K + 3
def capacity : Device → ℕ
 | C => 1000*K - 2
 | X => 10*K + 14

def screen : Plan → ℕ | reference => 2^21 | retained => 2^27
def validation : Plan → ℕ | reference => 2^20 | retained => 2^24
def units : Plan → ℕ | reference => 10^166 | retained => 10^72
def stable : Plan → ℕ | reference => 10^166 | retained => 10^134
def unitCap : Plan → ℕ | reference => 10^196 | retained => 10^137
def frameCap : Plan → ℕ | reference => 10^170 | retained => 10^76
def cycles : Plan → ℕ | reference => 5 | retained => 10^390
def reciprocal : Plan → ℕ | reference => 10^24 | retained => 10^440

def slot (p : Plan) (n : ℕ) := 4*n + 2*(screen p + 2^21) + validation p
def fresh (p : Plan) := slot p (10^24)
def main (p : Plan) := slot p (stable p)
def dual : ℕ := 2*(2^23+8192)
def nested (p : Plan) := 1+fresh p+dual+2*2^23
def other (p : Plan) := 19+2*screen p+3*5*10^9+12*10^10
def frames (p : Plan) := 32*(240*units p+other p)
def total (p : Plan) := 240*units p*nested p+other p+18*(main p+fresh p)
def controller (p : Plan) := (110*unitCap p+10^7+4*frames p+(240*units p+1)*10^29)*10^40
def M : ℕ := 10^69
def activation : ℕ := 10^240
def P : ℕ := M+activation
def supply (p : Plan) (d : Device) :=
  unitCap p*capacity d + K + frameCap p * P + 36*R
def crossing (p : Plan) (d : Device) := supply p d / (activation-M) + 1

theorem paid_schedule (p : Plan) :
    total p < unitCap p ∧ frames p < frameCap p ∧ controller p + 240*units p * activation < K ∧
    5*T*frames p + 8*18*(main p+fresh p)+10^12 < 10^200 ∧
    8*(fresh p+dual) + 20*2^23+10^10 < T ∧
    2*10^6*8192*100 + 10*validation p*8192 + 10^4*10^40 + 2*10^7 < 10^60 ∧
    8*10^6*cycles p*8*2000 < reciprocal p ∧
    8*10^6*20480000000000 < reciprocal p := by
  cases p <;> decide

theorem bit_and_feed :
    13+8+4096*(13+2)+5 = 61466 ∧ (12*301+1500 : ℕ) < 8192 ∧
    10^12*8192^3 < 10^40 ∧ 100*10^69 < T*10^50 ∧ 10^40*10^10 = 10^50 ∧
    10^90 < 2^301 ∧ 10^90 ≥ 2^298 := by decide

theorem crossing_strict (p : Plan) (d : Device) (k : ℕ) :
    supply p d < k*(activation-M) ↔ crossing p d ≤ k := by
  have hp : 0 < activation-M := by decide
  rw [← Nat.div_lt_iff_lt_mul hp]
  exact Iff.rfl

theorem certified (p : Plan) (d : Device) :
    supply p d < 2^8192 ∧ (crossing p d < cycles p ↔ p = retained) ∧
    (crossing p d - 1) * (activation-M) ≤ supply p d ∧
    supply p d < crossing p d * (activation-M) := by
  cases p <;> cases d <;> decide

theorem setup_threshold (a : ℝ)
    (h : 1 - 1/10000 - (51/100 : ℝ)^18 - 1/8000 ≤ a) :
    0.99976955 < a ∧ 0.706 < a*0.79 ∧ 0.86 < a*0.91 := by
  norm_num at h
  constructor
  · linarith
  constructor <;> linarith

theorem reduction_work (d : Device) :
    let ratio : ℕ := match d with | C => 38*10^25 | X => 38*10^27
    ratio * supply retained d * 100000000 < 4*999769*10^166*97*K := by
  cases d <;> decide

theorem reduction_count :
    39*10^28*unitCap retained*1000000 < 4*(999769-100)*10^166 := by decide

theorem marked_error :
    10^196*10^6*10^85 = (10^287 : ℕ) ∧
    (10^202*10^10*10^94 : ℕ) < 2^1024 ∧
    200*10^141*10^163 < 2^1024 ∧ 200*10^200*10^155 < 2^1280 := by decide

end RenewableSelfRevision.Report
