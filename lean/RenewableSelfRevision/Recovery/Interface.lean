import RenewableSelfRevision.Hardware.Conflict
import RenewableSelfRevision.Commit.Theorem
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

def survival : Plant → Set ℝ
  | .catalyst => Ioc 0.999 1
  | .exchange => Ioc 0.998 1
def stable : Plant → ℝ → ℝ
  | .catalyst,C => C*race 50
  | .exchange,C => C
def agree : Plant → ℝ → ℝ
  | .catalyst,C => C*race 5
  | .exchange,C => C*0.95
def oppose : Plant → ℝ → ℝ
  | .catalyst,C => C*race 3
  | .exchange,C => C*0.05

theorem limits (hs : C ∈ survival i) :
    stable i C ∈ Ioo (0.97:ℝ) 1 ∨ stable i C = 1 := by
  cases i with
  | catalyst =>
    have hh := race_bounds (j:=50) (by norm_num)
    obtain ⟨hl,hu⟩ := hs
    left
    exact ⟨lt_of_lt_of_le (by norm_num) (mul_le_mul hl.le hh.1.le (by norm_num)
       (by linarith)),lt_of_le_of_lt (mul_le_mul hu hh.2.le (by linarith) zero_le_one)
       (by norm_num)⟩
  | exchange =>
    obtain ⟨hl,hu⟩ := hs
    simp only [stable]
    exact hu.eq_or_lt.symm.imp (fun h => ⟨by linarith,h⟩) id

theorem tests (hs : C ∈ survival i) :
    0.82 < agree i C ∧ agree i C < 1 ∧ 0 < oppose i C ∧ oppose i C < 0.76 ∧
    0.080 < agree i C - oppose i C ∧
    0.204 < 1-(agree i C + oppose i C)/2 ∧
    (i = .exchange → 0.484 < 1-(agree i C + oppose i C)/2 ∧ oppose i C < 0.06) := by
  cases i with
  | catalyst =>
    obtain ⟨ha,hb⟩ := race_bounds (j:=5) (by norm_num)
    obtain ⟨hc,hd⟩ := race_bounds (j:=3) (by norm_num)
    obtain ⟨hl,hu⟩ := hs
    have h₁ := mul_le_mul hl.le ha.le (by norm_num) (by linarith)
    have h₂ := mul_le_mul hu hb.le (by linarith) zero_le_one
    have h₃ := mul_le_mul hl.le hc.le (by norm_num) (by linarith)
    have h₄ := mul_le_mul hu hd.le (by linarith) zero_le_one
    simp only [agree,oppose,reduceCtorEq,false_implies,and_true]
    constructor <;> [linarith; constructor <;> [linarith;constructor <;> [linarith;
      constructor <;> [linarith;constructor <;>linarith]]]]
  | exchange =>
    obtain ⟨hl,hu⟩ := hs
    simp only [agree,oppose,true_implies]
    repeat' constructor
    all_goals linarith

theorem eligibility (hs : C ∈ survival i) {v w : ℝ}
    (hv : |v-(1-(agree i C + oppose i C)/2)| ≤ 0.004)
    (hw : |w-(1-stable i C)| ≤ 0.004) :
    w < 0.04 ∧ w < 0.185 ∧ 0.185 < v ∧ 0.20 < v ∧ (i = .exchange → 0.48 < v) := by
  have hh : 0.97 < stable i C := (limits hs).elim And.left (fun h => by rw [h];norm_num)
  obtain ⟨_,_,_,_,_,h,h'⟩ := tests hs
  have hv' := (abs_le.mp hv).1
  have hw' := (abs_le.mp hw).2
  refine ⟨by linarith,by linarith,by linarith,by linarith,fun hi => ?_⟩
  linarith [(h' hi).1]

def sign (b : Bool) : ℝ := if b then 1 else -1
def value (i : Plant) (C : ℝ) (b arm : Bool) :=
  if arm = b then agree i C else oppose i C

theorem paired_diff (i : Plant) (C : ℝ) (b : Bool) :
    value i C b true-value i C b false =
      sign b * (agree i C-oppose i C) := by
  cases b <;> simp [value,sign]

end RenewableSelfRevision.Recovery
