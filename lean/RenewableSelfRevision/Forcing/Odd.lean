import RenewableSelfRevision.Forcing.Unbounded

noncomputable section
namespace RenewableSelfRevision.Forcing.Odd
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

structure Rates where
  u : ℝ
  v : ℝ
  hu : u ∈ Set.Ioo (0:ℝ) 1
  hv : v ∈ Set.Ioo (0:ℝ) 1

namespace Rates
variable (P : Rates)

def step : Bool → Bool → ℝ
  | true, true => 1-P.u
  | true, false => P.u
  | false, true => P.v
  | false, false => 1-P.v

theorem positive (i x : Bool) : 0 < P.step i x := by
  cases i <;> cases x <;> simp only [step] <;> linarith [P.hu.1,P.hu.2,P.hv.1,P.hv.2]

def block : Block Bool Bool where
  p := P.step
  dest _ x := x
  nn i x := (P.positive i x).le
  live i := ⟨i,P.positive i i⟩
  reach i j := .single ⟨j,P.positive i j,rfl⟩

theorem total (i : Bool) : ∑ x, P.block.p i x = 1 := by
  cases i <;> simp [block,step,add_comm]

def witness : P.block.Eigen where
  root := 1
  v _ := 1
  pos := one_pos
  positive _ := one_pos
  row i := by simp only [op_apply,mul_one,P.total]

theorem normalized (i x : Bool) : P.block.eigen.law.p i x = P.step i x := by
  rw [same_law _ _ P.witness]
  change P.step i x*1/(1*1) = _
  ring

def reversed : Rates := ⟨P.v,P.u,P.hv,P.hu⟩

theorem parity (i x : Bool) : P.reversed.block.p i x = P.block.p (!i) (!x) := by
  cases i <;> cases x <;> rfl

def bill (a : ℝ) : Bool → Bool → ℝ
  | true, true => a
  | false, false => -a
  | _, _ => 0

def calibration {a : ℝ} (h : log ((1-P.u)/(1-P.v)) = a) :
    Calibrated P.block P.reversed.block 1 (bill a) where
  rev := Equiv.prodComm _ _
  support i x := iff_of_true (P.positive i x) (P.reversed.positive x i)
  origin _ _ _ := rfl
  target _ _ _ := rfl
  positive := one_pos
  potential _ := 0
  ratio i x _ := by
    change log (P.step i x/P.reversed.step x i) = bill a i x/1 + 0 - 0
    cases i <;> cases x <;> simp only [step,bill,reversed,div_one,add_zero,sub_zero]
    · rw [←h,←log_inv,inv_div]
    · rw [div_self P.hv.1.ne',log_one]
    · rw [div_self P.hu.1.ne',log_one]
    exact h

def avg (g : Bool → ℝ) := (P.v*g true+P.u*g false)/(P.u+P.v)
def psi (g : Bool → ℝ) (i : Bool) :=
  if i then P.avg g else P.avg g - (g true-g false)/(P.u+P.v)

theorem solve (g : Bool → ℝ) :
    P.block.eigen.law.solve true g = P.psi g := by
  apply (P.block.eigen.law.anchor_bijective true).injective
  rw [solve_right]
  funext i
  have hp := add_pos P.hu.1 P.hv.1
  rw [anchor_eq]
  have hd (j x : Bool) : P.block.eigen.law.dest j x = x := rfl
  cases i <;> simp only [psi,avg,Markov.Law.avg,Fintype.sum_bool,hd,P.normalized,step,
    if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

theorem expectation (g : Bool → ℝ) : P.block.eigen.law.mean true g = P.avg g := by
  rw [mean_apply,P.solve];rfl

theorem center (a : ℝ) : P.block.localMean (bill a) true = a*(P.v-P.u)/(P.u+P.v) := by
  rw [localMean,P.expectation]
  simp only [avg,row,Fintype.sum_bool,smul_eq_mul,P.normalized,step,bill]
  ring

def spread (a : ℝ) := 4*a^2*P.u*P.v*(2-P.u-P.v)/(P.u+P.v)^3

theorem variance (a : ℝ) :
    covariance (bill a) (bill a) true P.block.eigen.law = P.spread a := by
  let Q := P.block.eigen.law
  let k := innovation (bill a) true Q
  have hd (j x : Bool) : P.block.eigen.law.dest j x = x := rfl
  have he (i x : Bool) : k i x =
      (2*a/(P.u+P.v)) *
        (if i then (if x then P.u else P.u-1) else (if x then 1-P.v else -P.v)) := by
    dsimp only [k,Q,innovation,solution,Sensitivity.mean]
    rw [P.solve,P.expectation]
    have hp := add_pos P.hu.1 P.hv.1
    cases i <;> cases x <;> simp only [psi,avg,hd,row,Fintype.sum_bool,smul_eq_mul,
      P.normalized,step,bill,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring
  change P.block.eigen.law.mean true (P.block.eigen.law.row (fun i x => k i x*k i x)) = _
  rw [P.expectation]
  have hp := add_pos P.hu.1 P.hv.1
  simp only [avg,spread,row,Fintype.sum_bool,smul_eq_mul,P.normalized,step,he,
    if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

end Rates
end RenewableSelfRevision.Forcing.Odd
