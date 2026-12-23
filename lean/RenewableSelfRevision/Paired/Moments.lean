import RenewableSelfRevision.Paired.Offers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
Population covariances for the five revision rules. All expectations here
are taken over offers before conditioning on survival or clipping deposits.
The four-offer average includes an independent Bernoulli flip, which A and
B ignore. This is the population law, not the fitted calibration sample.
-/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle

inductive Rule where
  | A | B | C | D | E
  deriving DecidableEq, Repr

def flipMean (f : Bool → ℝ) : ℝ := (3 * f false + f true) / 4

def meanFour (f : Act × Bool → ℝ) : ℝ :=
  (flipMean (fun z => f (.takeL, z)) + flipMean (fun z => f (.takeR, z)) +
   flipMean (fun z => f (.addL, z)) + flipMean (fun z => f (.addR, z))) / 4

def meanSix (f : JointOffer → ℝ) : ℝ :=
  (f .takeL + f .takeR + f .takeBoth + f .addL + f .addR + f .addBoth) / 6

/-- Symmetric debit covariance S and cross-covariance column C. -/
structure Moments where
  left : ℝ
  shared : ℝ
  right : ℝ
  cross : ℝ × ℝ

def covariance {α : Type} (avg : (α → ℝ) → ℝ) (x y : α → ℝ) : ℝ :=
  avg (fun a => x a * y a) - avg x * avg y

def moments {α : Type} (avg : (α → ℝ) → ℝ) (y : α → ℝ × ℝ) (j : α → ℝ) : Moments :=
  let x₁ := fun a => (y a).1
  let x₂ := fun a => (y a).2
  ⟨covariance avg x₁ x₁, covariance avg x₁ x₂, covariance avg x₂ x₂,
   covariance avg x₁ j, covariance avg x₂ j⟩

def markedDebit (x : Act × Bool) : ℝ × ℝ := fourDebit x.1

def population : Rule → Moments
  | .A => moments meanFour markedDebit (fun x => fourRevision false x.1)
  | .B => moments meanFour markedDebit (fun x => fourRevision true x.1)
  | .C => moments meanFour markedDebit (fun x => noisyRevision x.1 x.2)
  | .D => moments meanSix jointDebit (jointRevision false)
  | .E => moments meanSix jointDebit (jointRevision true)

theorem centered_debits :
    meanFour (fun a => (markedDebit a).1) = 0 ∧ meanFour (fun a => (markedDebit a).2) = 0 ∧
    meanSix (fun a => (jointDebit a).1) = 0 ∧ meanSix (fun a => (jointDebit a).2) = 0 := by
  norm_num [meanFour, meanSix, flipMean, markedDebit, fourDebit, jointDebit]

theorem half_rate :
    (∀ second, meanFour (fun x => fourRevision second x.1) = 1/2) ∧
    meanFour (fun x => noisyRevision x.1 x.2) = 1/2 ∧
    ∀ isE, meanSix (jointRevision isE) = 1/2 := by
  refine ⟨fun second => ?_, ?_, fun isE => ?_⟩
  · cases second <;> norm_num [meanFour, flipMean, fourRevision, mark]
  · norm_num [meanFour, flipMean, noisyRevision, fourRevision, mark]
  · cases isE <;> norm_num [meanSix, jointRevision]

theorem population_A : population .A = ⟨1/2, 0, 1/2, 1/4, 1/4⟩ := by
  norm_num [population, moments, covariance, meanFour, flipMean, markedDebit, fourDebit,
    fourRevision, mark]

theorem population_B : population .B = ⟨1/2, 0, 1/2, 1/4, -(1/4)⟩ := by
  norm_num [population, moments, covariance, meanFour, flipMean, markedDebit, fourDebit,
    fourRevision, mark]

theorem population_C : population .C = ⟨1/2, 0, 1/2, 1/8, 1/8⟩ := by
  norm_num [population, moments, covariance, meanFour, flipMean, markedDebit, fourDebit,
    noisyRevision, fourRevision, mark]

theorem population_D : population .D = ⟨2/3, 1/3, 2/3, 1/3, 0⟩ := by
  norm_num [population, moments, covariance, meanSix, jointDebit, jointRevision]

theorem population_E : population .E = ⟨2/3, 1/3, 2/3, 0, 0⟩ := by
  norm_num [population, moments, covariance, meanSix, jointDebit, jointRevision]

def Moments.mul (s : Moments) (v : ℝ × ℝ) : ℝ × ℝ :=
  (s.left * v.1 + s.shared * v.2, s.shared * v.1 + s.right * v.2)

def Moments.det (s : Moments) : ℝ := s.left * s.right - s.shared ^ 2

def weights : Rule → ℝ × ℝ
  | .A => fourWeights false
  | .B => fourWeights true
  | .C => (1/4, 1/4)
  | .D => (2/3, -(1/3))
  | .E => (0, 0)

/-- Each S is nonsingular, so the population weights solve S w = C uniquely. -/
theorem weights_solve (r : Rule) :
    0 < (population r).det ∧ (population r).mul (weights r) = (population r).cross := by
  cases r <;> norm_num [population_A, population_B, population_C, population_D, population_E,
    weights, fourWeights, Moments.det, Moments.mul]

theorem Moments.unique (s : Moments) (hd : s.det ≠ 0) {v : ℝ × ℝ}
    (hs : s.mul v = s.cross) (w : ℝ × ℝ) : s.mul w = s.cross ↔ w = v := by
  refine ⟨fun h => ?_, fun hw => hw.symm ▸ hs⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (h.trans hs.symm)
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    unfold Moments.det
    linear_combination s.right * h₁ - s.shared * h₂
  · apply mul_left_cancel₀ hd
    unfold Moments.det
    linear_combination s.left * h₂ - s.shared * h₁

theorem weights_unique (r : Rule) (w : ℝ × ℝ) :
    (population r).mul w = (population r).cross ↔ w = weights r :=
  (population r).unique (weights_solve r).1.ne' (weights_solve r).2 w

/-- For any solution S z = u, the theorem's Cᵀz is exactly the experimental
projection wᵀu of the rejected amounts. -/
theorem projection_identity (r : Rule) (u z : ℝ × ℝ) (hz : (population r).mul z = u) :
    project (population r).cross z = project (weights r) u := by
  rw [← (weights_solve r).2, ← hz]
  simp only [project, Moments.mul]
  ring

end RenewableSelfRevision.Paired
