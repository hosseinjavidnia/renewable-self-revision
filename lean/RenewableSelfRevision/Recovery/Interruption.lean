import RenewableSelfRevision.Recovery.Shock
import Mathlib.Probability.Distributions.Poisson
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open Guard Outcome ProbabilityTheory
open scoped NNReal

def consistent (b s : Bool) (R S : Bool → d.Ω → Path n) :=
  ∀ x, x ∈ d.goal s R b → d.run s R b x = d.run s S b x

theorem uninterrupted (b s : Bool) (R S : Bool → d.Ω → Path n) :
    d.consistent b s R S := by
  intro x hx
  have he := hx.1.1
  cases h : d.ok b quiet x <;>simp [run,actual,h,outcome] at he ⊢

theorem same_kernel (b : Bool) (R S : d.Cache → Bool → d.Ω → Path n) :
    d.kernel R b = d.kernel S b := by
  ext x E
  have he : d.goal x.1 (R x) b = d.goal x.1 (S x) b := by
    apply Subset.antisymm
    · intro w hw
      change completed i (outcome i (d.run x.1 (S x) b w))
      rw [←d.uninterrupted b x.1 (R x) (S x) w hw]
      exact hw
    intro w hw
    change completed i (outcome i (d.run x.1 (R x) b w))
    rw [←d.uninterrupted b x.1 (S x) (R x) w hw]
    exact hw
  rw [paths,paths,he]

/-- One exogenous change before loading, followed by no additional
change. The two independent increment lengths sum to the full duration. -/
theorem wait (a t r : ℝ≥0) :
    poissonPMF (a*t) 1 * poissonPMF (a*r) 0 =
      ENNReal.ofReal (a*t*exp (-(a*((t:ℝ)+r)))) := by
  change ENNReal.ofReal (poissonPMFReal _ 1) * ENNReal.ofReal (poissonPMFReal _ 0) = _
  rw [←ENNReal.ofReal_mul poissonPMFReal_nonneg]
  congr 1
  simp only [poissonPMFReal,NNReal.coe_mul,pow_one,Nat.factorial_one,Nat.cast_one,div_one,
    pow_zero,Nat.factorial_zero]
  ring_nf
  rw [mul_assoc, ← exp_add,sub_eq_add_neg]

theorem extra (s : Bool) (a t r : ℝ≥0) (ha : 0 < a) (ht : 0 < t)
    (R : Bool → d.Ω → Path n) :
    let F := {w | completed i (outcome i (d.nominal true s w))}
    0 < ENNReal.ofReal (a*t*exp (-(a*((t:ℝ)+r)))) * ENNReal.ofReal i.strong ∧
    ENNReal.ofReal (a*t*exp (-(a*((t:ℝ)+r)))) * ENNReal.ofReal i.strong ≤
      poissonPMF (a*t) 1 * poissonPMF (a*r) 0 * d.μ F := by
  intro F
  have hs : 0 < i.strong := i.bounds.1.trans i.bounds.2.1
  have hh : d.goal s R true ⊆ F := by
    intro w hw
    have hu := hw.1.1
    cases he : d.ok true quiet w
    · simp [outcome,run,actual,he] at hu
    change completed i (outcome i (d.actual true s (R true) w)) at hw
    rw [actual,if_pos he] at hw
    exact hw
  have he : i.strong < d.μ.real (d.goal s R true) := by
    refine lt_of_lt_of_le ?_ (d.paid true s R).1
    linarith [(show i.ideal ≤ d.top from (terminal_ok d.final_ok).1.1),i.bounds.2.2.1,d.small.2,
      show 0.001 < i.ideal-i.strong by cases i <;>norm_num [Plant.ideal,Plant.strong,lottery.1];linarith [paired.1]]
  rw [wait]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ENNReal.ofReal_pos.mpr hs).ne',
    mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal he.le).trans (ENNReal.ofReal_toReal_le.trans
      (measure_mono hh)))⟩

end Desk
end Tape
end RenewableSelfRevision.Recovery
